module
public import WeakUnits.RoofMaps

@[expose] public section

/-! # One interval in one row of a three-dimensional composite -/
namespace WeakUnits.Rewriting.Strict3.Sheet
open Theta Interval Stack
variable {E : Type} {M : Strict3 E} {X Y : Roof} {x : Stack.Board}

theorem block_interval (p : M.Sheet Y) (f : Enriched.Pick (S := theta 2) x Y)
    (r : Fin x.len) (k l u v) (d : Chain M.high.row Y.len)
    (w : Fin Y.len → M.high.hom) (i j a b)
    (h : ∀ t : Fin Y.len, i ≤ t.val → t.val < j →
      w t = (((p.side t).pull (f t)).string r).part k l u v) :
    ((p.block f i j a b).string r).part k l u v = d.eval i j a b w := by
  induction a with
  | refl =>
    rw [block_point,Chain.eval_nil]
    rfl
  | @step j a ih =>
    rw [block_mul p f i j (j+1) a (Nat.le_succ _) b,Inside.string_mul,M.bySide_part,
      ih (Nat.le_of_lt b) (fun t g z => h t g (Nat.lt_succ_of_lt z)),
      block_edge p f ⟨j,b⟩,Chain.eval_step d i j a b,h ⟨j,b⟩ a (Nat.lt_succ_self j)]
    rfl

theorem edge_interval (q : M.Sheet Y) (d : Hom X Y) (i : Place X.down)
    (k l u v) (f : Hom X.down Y.down) (e : Roof.project d = f)
    (j : Fin Y.len) (h : Cross d.outer i.1 j)
    (w : Place Y.down → M.high.hom)
    (g : ∀ t (s : Cross (Hom.outer (d.inner i.1 j h)) i.2 t), w ⟨j,t⟩ = (((q.side j).string t).res
      (Hom.outer (Hom.inner (d.inner i.1 j h) i.2 t s))).part k l u v) :
    q.down.across f i w j =
      (((q.side j).pull (d.inner i.1 j h)).string i.2).part k l u v := by
  subst f
  unfold Label.across
  erw [M.high.stack.enriched.picked (Roof.project d) h,Label.slice_outer]
  apply Chain.portion_eq
  · intro r z
    exact ((q.side j).base_vertex r z).trans ((q.side j).slice_vertex _ _ _ _ _ r z).symm
  intro t b
  erw [Label.slice_edge,(M.grouped .vertical).enriched.picked (d.inner i.1 j h) b]
  exact g t b

theorem actual_parts (q : M.Sheet Y) {f : Hom X.down Y.down}
    (d : Roof.Routes (X := X) (Y := Y) f) (i : Place X.down) (k l u v)
    (w : Place Y.down → M.high.hom)
    (g : ∀ j h, w j = (((q.side j.1).string j.2).res (d i j h)).part k l u v) :
    (((q.pull (Roof.rise d)).side i.1).string i.2).part k l u v =
      q.down.portion f i w := by
  erw [pull_side]
  unfold Label.portion Chain.portion
  apply block_interval
  intro j a b
  have h : Cross f.outer i.1 j := ⟨a,b⟩
  erw [M.outside.picked (Roof.rise d) (i := i.1) (j := j) h]
  apply edge_interval q (Roof.rise d) i _ _ _ _ f (Roof.outer_rise d) j h w
  intro t r
  exact g ⟨j,t⟩ ⟨h,r⟩

end WeakUnits.Rewriting.Strict3.Sheet
