module
public import WeakUnits.RegisteredFlags

@[expose] public section

/-! # All assertions of Theorem 3.2 on the events used by Section 4 -/

namespace WeakUnits.Rewriting.Computad
open Cube Marked Orders Histories Words Factorizations Cutting
open Marked.Register (Event history represents display)
variable {P : Rules} {Z : Three P} {C : Computad Z}
    {x y z : C.graph.Obj}
noncomputable section
namespace Occurrences

/-- The occurrence set is exactly the one in the strict subdivision
comparison. There is no input path or choice of an initial numbering. -/
structure Schedule (a : C.Top x y) : Prop where
  finite : (data a).base.Nodup ∧ (∀ i, i ∈ (data a).base) ∧
    (data a).base.length = a.val.count
  strict : (∀ i, ¬ R a i i) ∧ (∀ i j k, R a i j → R a j k → R a i k)
  histories : ∀ l, Reading a l ↔ ∃ w, run a w l ∧ ∀ u, run a u l → u = w
  linear : ∀ w, (data a).base.Perm w ∧ Orders.Extends (R a) w ↔
    ∃ l, run a w l ∧ ∀ k, run a w k → k = l
  exchange : ∀ t, Reach (history a.val) t → ∀ i j v, Flip i j (labels t) v →
    ((∃ u, Move t u ∧ labels u = v) ↔ ¬ R a i j ∧ ¬ R a j i)
  flags : a ≠ C.id₃ (C.src a) → Flags a
  idle : a = C.id₃ (C.src a) ↔ ∀ _ : E a, False

theorem schedule (a : C.Top x y) : Schedule a := by
  let D := data a
  have l : D.base.length = a.val.count := Cutting.size (top3 Z) D
  refine ⟨⟨D.nodup,D.all,l⟩,⟨D.irr,D.trans⟩,?_,?_,?_,flags a,?_⟩
  · intro k
    refine (reading_iff _ _).trans ?_
    refine ⟨fun v => ?_,fun ⟨s,r,_⟩ => D.valid.mpr ⟨s,r⟩⟩
    obtain ⟨w,r⟩ := D.valid.mp v
    exact ⟨w,r,fun _ t => D.named t r⟩
  · intro w
    refine ⟨fun v => ?_,fun ⟨_,t,_⟩ => D.orders t⟩
    obtain ⟨k,r⟩ := D.schedule v.1 v.2
    exact ⟨k,r,fun _ t => D.actual t r⟩
  · intro t h i j v f
    have e := executable_iff (system (represents a.val).enum.1) (x := ⟨t,h⟩) f
    exact Iff.trans ⟨fun ⟨u,g,p⟩ => ⟨⟨u,h.trans (.step g)⟩,g,p⟩,
      fun ⟨u,g,p⟩ => ⟨u.val,g,p⟩⟩ e
  · constructor
    · intro t
      apply (spaceBook Z).no_events
      have b : ¬ 0 < a.val.count := fun h => (genuine a).mpr h t
      exact Nat.eq_zero_of_not_pos b
    intro z
    apply Classical.byContradiction
    intro k
    have e : 0 < D.base.length := l.symm ▸ (genuine a).mp k
    exact z (D.base.get ⟨0,e⟩)

end Occurrences
end
end WeakUnits.Rewriting.Computad
