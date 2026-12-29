module
public import Geometry.LocalLiftingClass

@[expose] public section

/-! # The injective model category localized at any presented family of tests -/
namespace WeakUnits.Geometry.Sites.Recognition
open CategoryTheory Limits Opposite MorphismProperty
open Theta
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I}

open WeakUnits.Geometry.Recognition
variable (P : Presented I)
open HomotopicalAlgebra

/-- A model structure for each presentation. The class of weak
equivalences depends on the presentation, even on a fixed site. -/
@[instance_reducible] def model : ModelCategory (Full I) := by
  have := first I
  have := closed I
  have := three P
  exact (tests P).model (trivial_inverted P) (closed_class P)

theorem generates : letI := model P
    letI := first I
    (tests P).derived.rlp.llp = trivialCofibrations (Full I) := by
  have := first I
  have := closed I
  have := three P
  exact (tests P).generated (trivial_inverted P) (closed_class P)

theorem factorizations : HasFunctorialFactorization (acyclic P) (acyclic P).rlp := by
  have := first I
  have := closed I
  have := three P
  exact (tests P).second_functorial (trivial_inverted P) (closed_class P)

theorem trivial_fibrations : letI := model P
    trivialFibrations (Full I) = (monomorphisms (Full I)).rlp := by
  have := first I
  have := closed I
  have := three P
  exact (tests P).trivial (trivial_inverted P) (closed_class P)

theorem left (f : A ⟶ B) : letI := model P
    Cofibration f ↔ Mono f := by
  let := model P
  exact cofibration_iff f

theorem equivalences (f : A ⟶ B) : letI := model P
    WeakEquivalence f ↔ P.tested f := by
  let := model P
  exact weakEquivalence_iff f

theorem fibration (p : X ⟶ Y) : letI := model P
    Fibration p ↔ (acyclic P).rlp p := by
  let := model P
  exact fibration_iff p

end
end WeakUnits.Geometry.Sites.Recognition
