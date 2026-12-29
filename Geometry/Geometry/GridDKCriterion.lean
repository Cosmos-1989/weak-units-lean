module
public import Geometry.CompleteAlgebraCriterion
public import Geometry.GridUniversal
public import WeakUnits.DKCompletionLocalization

@[expose] public section

/-! # The Dwyer–Kan mapping test on the ordinary product of simplex categories -/
namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect.Algebra.DwyerKan (Input Test mapping_iff completion_iff)
variable {n : ℕ} {F G : Diagrams (n+1)}

local instance modelForGridDKCriterion : ModelCategory SSet.{0} := KanQuillen.model

variable (d : Input (presheaf F)) (e : Input (presheaf G))
include d e

theorem dk_tested (f : F ⟶ G) :
    Test e (presheafMap f) ↔ tested (n+1) f :=
  (mapping_iff d e (presheafMap f)).trans (read_test f).symm

theorem dk_mapping (f : F ⟶ G) :
    Test e (presheafMap f) ↔
      ∀ H, Folded H → WeakEquivalence (pre f H) :=
  (dk_tested d e f).trans (forall_congr' fun _ =>
    forall_congr' fun _ => (KanQuillen.weak _).symm)

theorem dk_completion (f : F ⟶ G) :
    tested (n+1) f ↔
      Theta.Positive.Theory.Pointwise (Theta.Positive.Rect.Multi.OuterStep.map (presheafMap f)) :=
  (dk_tested d e f).symm.trans (completion_iff d e (presheafMap f))

end
end WeakUnits.Geometry.Multi
