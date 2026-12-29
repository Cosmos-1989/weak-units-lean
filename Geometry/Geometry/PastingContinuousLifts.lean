module
public import Geometry.KanQuillenLifts
public import Geometry.EnrichedPastingModel

@[expose] public section

/-! # Continuous families of extensions for the three cellular attachments -/
namespace WeakUnits.Geometry.Sites.PastingStep
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.NerveStep
open PushoutProduct (restriction)
noncomputable section
universe v
variable {n : ℕ} {A B X Y : Full (theta n)} {u : A ⟶ B}

def FamilyTest (P : Presented (theta n)) (f : A ⟶ B) : Prop :=
  letI := Recognition.model P
  ∀ {X Y : Full (theta n)} (p : X ⟶ Y), Fibration p →
    KanQuillen.LiftTest.{v} (restriction f p)

theorem TrivialIn.lifts {P : Presented (theta n)} (h : TrivialIn P u) : FamilyTest.{v} P u :=
  fun p k => KanQuillen.lift_test _ (h.enriched p k).1

structure Families (u : A ⟶ B) : Prop where
  segal : FamilyTest.{v} (PastingStep.segal n) u
  complete : FamilyTest.{v} (Presented.completeTheta n) u
  truncated : FamilyTest.{v} (Presented.topTheta n) u

theorem LocalCofibration.families (h : LocalCofibration u) : Families.{v} u :=
  ⟨h.segal.lifts,h.complete.lifts,h.truncated.lifts⟩

open Rewriting
namespace Model

theorem theorem_1_3_lifts {P : Rules} {Z : Three P} (C : Computad Z) :
    Families.{v} (comparison C.first) ∧ Families.{v} (comparison C.second) ∧
      Families.{v} (comparison C.third) :=
  ⟨(theorem_1_3 C).1.chosen.families,(theorem_1_3 C).2.1.chosen.families,
    (theorem_1_3 C).2.2.chosen.families⟩

end Model

end
end WeakUnits.Geometry.Sites.PastingStep
