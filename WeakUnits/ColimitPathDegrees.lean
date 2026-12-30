module
public import WeakUnits.ColimitNerveMap

@[expose] public section

/-! # Acyclicity and automatic local lifting in the three obstruction degrees -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Attachment Bar Bar.Diagram.Base
open Pasting (Arrow Simp Map Homotopic Contraction KanObject HEquiv SimpIso)
open Pasting.Arc (atEnd)
open Pasting.Fillers (finish Acyclic Level between between_kan terminate basepoint)
open Pasting.Fillers.Moving (side)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}
namespace Term.Colimit
variable {p : Cell P} (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (full A.collected) Y).obj 0) (g : (space A.boundaryPart Y).obj 1)
    (h : ∀ j, (select Y (top A.boundaryPart)).app (e j) = atEnd g j)
    (k : SegalFibrant (system n) Y)

variable {i : (presentations p).Obj} (u : Obstruction.Connected (presentations p).Hom i)

include h in
theorem any_degree (k : SegalFibrant (system n) Y) (a : Contracts (presentations p)) :
    Acyclic (paths A e g) :=
  Stage.contractible_index A.local_proper k (Interval.problem e g h) (contraction A a)

include u h

theorem degree_three (z : Target 1 Y) : Acyclic (paths A e g) :=
  Stage.zero_type A.local_proper z.fibrant (connected A u) (lift_level A e g h z)

theorem degree_two (z : Target 2 Y) (r : Extends A e g) :
    Acyclic (paths A e g) :=
  Stage.one_type A.local_proper z.fibrant (connected A u) (lift_level A e g h z)
    ((extends_iff A e g).mp r)

theorem contractible {r : Nat} (z : Target (r+1) Y)
    (a : 1 < r → Nonempty (Contracts (presentations p))) (w : Extends A e g) :
    Acyclic (paths A e g) := by
  by_cases l : 1 < r
  · exact any_degree A e g h z.fibrant (Classical.choice (a l))
  have d : r = 0 ∨ r = 1 := by omega
  rcases d with rfl | rfl
  · exact degree_three A e g h u z
  exact degree_two A e g h u z w

theorem automatic {r : Nat} (z : Target (r+1) Y)
    (a : 1 < r → Nonempty (Contracts (presentations p))) (ne : r ≠ 1) :
    Extends A e g := by
  apply (extends_iff A e g).mpr
  by_cases l : 1 < r
  · exact Acyclic.point (any_degree A e g h z.fibrant (Classical.choice (a l)))
  obtain rfl : r = 0 := by omega
  exact Acyclic.point (degree_three A e g h u z)

end Term.Colimit
end
end WeakUnits.Theta.Positive.PureSite
