module
public import WeakUnits.LiveIntervals

@[expose] public section

/-! # Preservation of collapse by a nondegenerate two-level label -/
namespace WeakUnits.Interval.Stack.Label
open Theta Pasting Collapse Collapse.Wreath Site
variable {C : Type} {A B : Category C} {T : Stack A B} {X Y : Board}
    (G : Measure A B) {p : Label T Y} {f : Hom X Y}

include G
theorem lower_live (s : Persists A B) (h : p.base.Positive) {i j}
    (e : Cross f.outer i j) : ¬ B.Idle ((p.pull f).base.edge i) := by
  rw [base_edge]
  let g := T.enriched.pick f i
  let n := Shape.len (X.slot i)
  have hj := h j
  rw [base_edge] at hj
  have pos : ¬ B.Idle ((p.slice g 0 n (Nat.zero_le _) (Nat.le_refl _)).edge j) := by
    rw [slice_edge]
    exact G.live s hj _ _ _ _
  exact G.width.pos (Nat.lt_of_lt_of_le (G.width.ne pos) (G.width.cross _ e))

theorem upper_live (h : ∀ j, (p.string j).Positive) {i j}
    (e : Cross f.outer i j) {k l} (u : Cross (Hom.outer (f.inner i j e)) k l) :
    ¬ A.Idle (((p.pull f).string i).edge k) := by
  let g := T.enriched.pick f i
  have pos : ¬ A.Idle ((p.slice g k.val (k.val+1) (Nat.le_succ _) k.isLt).edge j) := by
    erw [slice_edge,show g j = _ from T.enriched.picked f e]
    exact G.height.pos (Nat.lt_of_lt_of_le (G.height.ne (h j l)) (G.height.cross _ u))
  exact G.height.pos (Nat.lt_of_lt_of_le (G.height.ne pos)
    (Chain.edge_le G.height.rank G.across j e.1 e.2))

theorem preserves (s : Persists A B)
    (h : Nondegenerate (Support.thetaSystem 2) T.enriched.nerve (x := Y) p) :
    Preserves (X := T.enriched.nerve) (Support.thetaSystem 2) (z := Y) p := by
  obtain ⟨t,v⟩ := (reduced G.height.directed (p := p)).mp h
  intro X f u
  change Board at X
  change Hom X Y at f
  have w := single (thetaClosed 2) u
  let c : Unit → Hom X Y := fun _ => f
  apply (reduced G.height.directed (p := p.pull f)).mpr
  constructor
  · intro i
    obtain ⟨⟨_,j,e⟩⟩ := hit (thetaClosed 1) (Y := fun _ => Y) (p := c) w i
    exact lower_live G s t e
  intro i k
  have y := free_col (B := fun _ => Y) (p := c) w i
  let D := fun j : Hits (B := fun _ => Y) c i => (Y.slot j.2.val : OrdinalShape)
  obtain ⟨⟨⟨_,j,e⟩,l,b⟩⟩ := hit (thetaClosed 0) (X := X.slot i) (Y := D)
    (p := column (B := fun _ => Y) c i) y k
  exact upper_live G v e b

end WeakUnits.Interval.Stack.Label
