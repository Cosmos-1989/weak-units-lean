module
public import WeakUnits.VaryTiles

@[expose] public section

/-! # The region of a row or a subrow inside a two-dimensional base -/
namespace WeakUnits.Interval.Stack.Label
open Theta Pasting Cutting Words
variable {G C : Type} {M : Model G C} {K : Book M}
    {A B : Category C} {T : Stack A B} {X Y : Board}
    (U : Lower K A) (V : Lower K B) (q : Label T Y)

def row (j : Fin Y.len) (t : Place Y) := t.1 = j

def taken (T : Stack A B) (f : Hom X Y) (i : Place X) (j : Fin Y.len) (t : Place Y) :=
  ∃ l, Cross (Hom.outer (T.enriched.pick f i.1 j)) i.2 l ∧ t = ⟨j,l⟩

theorem row_unique (j l) (t : Place Y) (e : row j t) (d : row l t) : j = l :=
  e.symm.trans d

theorem taken_row (f : Hom X Y) (i : Place X) (j : Fin Y.len) (t : Place Y)
    (g : taken T f i j t) : row j t := by
  obtain ⟨_,_,rfl⟩ := g
  rfl

theorem taken_unique (T : Stack A B) (f : Hom X Y) (i : Place X) (j l) (t : Place Y)
    (e : taken T f i j t) (d : taken T f i l t) : j = l :=
  row_unique j l t (taken_row _ _ _ _ e) (taken_row _ _ _ _ d)

theorem visits_iff (T : Stack A B) (f : Hom X Y) (i : Place X) (t : Place Y) :
    Visits f i t ↔ ∃ j, Cross f.outer i.1 j ∧ taken T f i j t := by
  constructor
  · rintro ⟨u,v⟩
    refine ⟨_,u,_,?_,rfl⟩
    erw [T.enriched.picked f u]
    exact v
  rintro ⟨j,u,k,v,rfl⟩
  erw [T.enriched.picked f u] at v
  exact ⟨u,v⟩

include U in
theorem row_regions (j : Fin Y.len) :
    Nonempty (K.Regions (q.base.edge j) q.tile (row j)
      (fun s => (q.string j).all (fun l => s ⟨j,l⟩))) := by
  have h := U.interval (q.string j) (b := q.tile)
    (P := fun l t => t = ⟨j,l⟩)
    (v := fun k s => s ⟨j,k⟩)
    (fun k => Book.Regions.one K q.tile ⟨j,k⟩)
    (fun _ _ _ e d => eq_of_heq (Sigma.mk.inj (e.symm.trans d)).2)
    0 _ (Nat.zero_le _) (Nat.le_refl _)
  rw [base_edge]
  have e : row j = fun t => ∃ k : Fin (Shape.len (Y.slot j)),
      0 ≤ k.val ∧ k.val < Shape.len (Y.slot j) ∧ t = (⟨j,k⟩ : Place Y) := by
    funext ⟨l,x⟩
    apply propext
    constructor
    · intro u
      obtain rfl : l = j := u
      exact ⟨x,Nat.zero_le _,x.isLt,rfl⟩
    rintro ⟨k,_,_,u⟩
    exact congrArg Sigma.fst u
  rw [e]
  exact h

include U in
theorem line_regions (f : Hom X Y) (i : Place X) (j : Fin Y.len) :
    Nonempty (K.Regions ((q.line f i).edge j) q.tile (taken T f i j)
      (fun s => q.across f i s j)) := by
  let r := Hom.outer (T.enriched.pick f i.1 j)
  have h := U.interval (q.string j) (b := q.tile)
    (P := fun l t => t = ⟨j,l⟩)
    (v := fun k s => s ⟨j,k⟩)
    (fun k => Book.Regions.one K q.tile ⟨j,k⟩)
    (fun _ _ _ e d => eq_of_heq (Sigma.mk.inj (e.symm.trans d)).2)
    _ _ (r.mono _ _ (Nat.le_of_lt i.2.isLt) i.2.isLt (Nat.le_succ _)) (r.bound _ i.2.isLt)
  rw [line_edge]
  unfold taken
  simp only [Cross,and_assoc]
  exact h

include U V in
theorem combine_regions : Nonempty (K.Regions q.base.total q.tile (fun _ => True) q.combine) :=
  V.factors q.base (P := row)
    (v := fun j s => (q.string j).all (fun l => s ⟨j,l⟩))
    (fun j => Classical.choice (q.row_regions U j)) row_unique (fun _ => ⟨_,rfl⟩)

include U V in
theorem part_regions (f : Hom X Y) (i : Place X) :
    Nonempty (K.Regions ((q.pull f).tile i) q.tile (Visits f i) (q.portion f i)) := by
  rw [← q.line_outer f i,show Visits f i = _ from funext fun t =>
    propext (visits_iff T f i t)]
  simp only [Cross,and_assoc]
  exact V.interval (q.line f i) (P := taken T f i)
    (v := fun j s => q.across f i s j)
    (fun j => Classical.choice (q.line_regions U f i j)) (taken_unique T f i) _ _ _ _

end WeakUnits.Interval.Stack.Label
