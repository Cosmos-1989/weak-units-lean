module
public import WeakUnits.Skeleton

@[expose] public section

/-! # Nondegenerate labels are exactly positive bases with positive strings -/
namespace WeakUnits.Interval
open Theta Collapse
variable {C G : Type} {A B : Category C} {M : Words.Model G C}
  {K : Cutting.Book M} {n : Nat}

/-- A string of nonidentity arrows cannot compose to an identity. -/
def Directed (A : Category C) := ∀ {n} (p : Chain A n), p.Positive → A.Idle p.total → n = 0

theorem Attached.directed (h : Attached K A) : Directed A := by
  intro n p t e
  exact Nat.eq_zero_of_not_pos (fun g =>
    Chain.positive_part t g (Nat.le_refl _) h e)

namespace Stack
variable {T : Stack A B} {X : Board}

theorem idle_of_base (D : Directed A) (p : Chain A n) (h : p.Positive)
    (e : B.Idle p.total) (T : Stack A B) :
    p = T.unit (B.src p.total) n := by
  have u : A.Idle p.total := by
    rw [show p.total = _ from e]
    exact T.point _
  obtain rfl := D p h u
  apply Chain.ext
  intro i j a b
  exact (p.congr (show i = 0 by omega) (show j = 0 by omega)
    (c := Nat.zero_le _) (d := Nat.le_refl _)).trans e

namespace Label
variable {p : Label T X}

theorem active_base (d : Directed A) (h : p.Proper) (k : ∀ j, (p.string j).Positive) :
    p.base.Positive := by
  intro i e
  rw [base_edge] at e
  exact h i (idle_of_base d _ (k i) e T)

theorem proper_of_base (h : p.base.Positive) : p.Proper := by
  intro i e
  apply h i
  rw [base_edge]
  exact congrArg (Chain.total (A := A) (n := Shape.len (X.slot i))) e

theorem reduced (d : Directed A) :
    Nondegenerate (Support.thetaSystem 2) T.enriched.nerve (x := X) p ↔
    p.base.Positive ∧ ∀ j, (p.string j).Positive := by
  refine (Enriched.Panel.nondegenerate_iff (thetaClosed 1) (p := p)).trans ?_
  have k : (∀ i, Nondegenerate (Support.thetaSystem 1) T.enriched.hom (p.col i)) ↔
      ∀ i, (p.string i).Positive :=
    forall_congr' fun i => ordinary_iff (A := A) (X := X.slot i) (p := p.string i)
  rw [k]
  exact ⟨fun h => ⟨active_base d h.1 h.2,h.2⟩,fun h => ⟨proper_of_base h.1,h.2⟩⟩

end Label
end Stack
end WeakUnits.Interval
