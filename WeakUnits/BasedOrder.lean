module
public import WeakUnits.TopStringFlags

@[expose] public section

/-! # Event orders, linear extensions and ideal flags on the same based arrow -/

namespace WeakUnits.Rewriting.Computad
open Cube Marked
variable {P : Rules} {Z : Three P} {C : Computad Z}
    {x y : C.graph.Obj} {I : Type}

open Orders Histories
def Reading (a : C.Top x y) (l : Steps3 Z) :=
  ∃ p h, C.readPath p h = a ∧ p.steps = l

theorem reading_iff (a : C.Top x y) (l : Steps3 Z) :
    Reading a l ↔ a.val.Presents l := by
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨p,rfl,rfl⟩
  rintro ⟨p,e,rfl⟩
  have h := a.property
  rw [e] at h
  exact ⟨p,h,Subtype.ext e.symm,rfl⟩

/-- Theorem 3.2 with one and the same event set in all assertions.
Any based presentation can be used for the initial numbering. -/
theorem theorem_3_2 (a : C.Top x y) (p : Path3 Z) (h : C.graph.Walk x p.src.src y)
    (e : C.readPath p h = a) :
    let l := p.steps
    (∀ i, ¬ precedes l i i) ∧
    (∀ i j k, precedes l i j → precedes l j k → precedes l i k) ∧
    (∀ k, Reading a k ↔ ∃ w, Graph l k w ∧ ∀ v, Graph l k v → v = w) ∧
    (∀ w, (List.finRange l.length).Perm w ∧ Orders.Extends (precedes l) w ↔
      ∃ k, Graph l k w ∧ ∀ k', Graph l k' w → k' = k) ∧
    (∀ t, Reach (number l) t → ∀ i j v, Flip i j (labels t) v →
      ((∃ u, Move t u ∧ labels u = v) ↔ ¬ precedes l i j ∧ ¬ precedes l j i)) ∧
    (a ≠ C.id₃ (C.src a) → ByIdeals a p) ∧
    (a = C.id₃ (C.src a) ↔ ∀ _ : Fin l.length, False) := by
  have k : a.val = Cell3.ofPath p := congrArg Subtype.val e.symm
  have n : a.val.count = p.steps.length := congrArg Cell3.count k
  refine ⟨(strict_order _).1,(strict_order _).2,?_,linearization _,
    fun _ w _ _ _ f => execute w f,?_,?_⟩
  · intro t
    rw [reading_iff,k,Cell3.presents_iff]
    exact intrinsic _ _
  · intro u
    exact by_ideals k (n ▸ (genuine a).mp u)
  · constructor
    · intro t i
      exact (genuine a).mpr (by rw [n]; exact Nat.zero_lt_of_lt i.isLt) t
    · intro t
      apply Classical.byContradiction
      intro v
      exact t ⟨0,n ▸ (genuine a).mp v⟩

end WeakUnits.Rewriting.Computad
