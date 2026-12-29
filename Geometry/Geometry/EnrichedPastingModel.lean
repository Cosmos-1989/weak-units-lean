module
public import Geometry.ModelPushoutProduct
public import Geometry.PastingModelCategory

@[expose] public section

/-! # Relative mapping-space form of the three free-attachment comparisons -/
namespace WeakUnits.Geometry.Sites.PastingStep
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.NerveStep
open WeakUnits.Geometry.Sites.Recognition (model)
open PushoutProduct (restriction)
variable {n : ℕ} {A B X Y : Full (theta n)} {u : A ⟶ B}

def EnrichedIn (P : Presented (theta n)) (f : A ⟶ B) : Prop :=
  letI := model P
  ∀ {X Y : Full (theta n)} (p : X ⟶ Y), Fibration p →
    Small.Trivial (restriction f p) ∧ Small.weak (restriction f p)

theorem TrivialIn.enriched {P : Presented (theta n)} (h : TrivialIn P u) : EnrichedIn P u := by
  let := model P
  intro X Y p k
  exact (PushoutProduct.sm7 u p P h.1 k).2 (.inl h.2.1)

structure Enriched (u : A ⟶ B) : Prop where
  segal : EnrichedIn (PastingStep.segal n) u
  complete : EnrichedIn (Presented.completeTheta n) u
  truncated : EnrichedIn (Presented.topTheta n) u

theorem LocalCofibration.enriched (h : LocalCofibration u) : Enriched u :=
  ⟨h.segal.enriched,h.complete.enriched,h.truncated.enriched⟩

open Rewriting
namespace Model

theorem enriched_theorem_1_3 {P : Rules} {Z : Three P} (C : Computad Z) :
    Enriched (comparison C.first) ∧ Enriched (comparison C.second) ∧
    Enriched (comparison C.third) :=
  ⟨(theorem_1_3 C).1.chosen.enriched,(theorem_1_3 C).2.1.chosen.enriched,
    (theorem_1_3 C).2.2.chosen.enriched⟩

end Model

end
end WeakUnits.Geometry.Sites.PastingStep
