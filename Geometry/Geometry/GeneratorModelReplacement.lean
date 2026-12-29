module
public import Geometry.ReplacementWithSections
public import Geometry.ModelPresentations
public import WeakUnits.SectionLemma

@[expose] public section

/-! # The specified fibrant replacement used by the strict section in dimension four -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PrescribedFillers.Tower
open Rewriting.Construction
open Rewriting.Construction.Tower (Choices)
open Rewriting.Construction.Tower.Replacement (Index local_test choices)
open Presented (completeTheta topTheta)
variable {A B : Full (theta 4)}

abbrev C := completeTheta 4
abbrev family := Rewriting.Construction.Tower.Replacement.tests
open Realization.Completion.Specified (combined)

theorem local_gen (i : Index) : C.tested (transform (family i).inc) :=
  (C.read_test _).mpr (local_test i)

def presentation : Presented (theta 4) where
  models := C.models
  condition := C.condition
  agrees := C.agrees
  theory := {
    Key := C.theory.Key ⊕ Index
    test := combined family
    fibrant := C.theory.fibrant
    valid := by
      intro X k i
      cases i with
      | inl j => exact C.theory.valid k j
      | inr j => exact C.theory.local_trivial (family j).mono (local_test j) k
    criterion h e := C.theory.criterion h (fun i => e (.inl i)) }

theorem same_tests : combined family = enlargedTests C family := by
  funext i
  cases i <;> rfl

theorem same_theory {H : Pre (theta 4) → Prop} {a b : Theory H}
    (e : a.Key = b.Key) (v : HEq a.test b.test) : a = b := by
  cases a
  cases b
  cases e
  cases v
  rfl

theorem same : presentation = supplemented C family local_gen := by
  have e : presentation.theory = (supplemented C family local_gen).theory :=
    same_theory rfl (heq_of_eq same_tests)
  exact congrArg (fun t : Theory C.condition => (⟨C.models,C.condition,t,C.agrees⟩ :
    Presented (theta 4))) e

abbrev R := presentation.replacement
abbrev eta := presentation.unit

theorem read_object (X : Full (theta 4)) :
    read (R.obj X) = Rewriting.Construction.Tower.Replacement.obj (read X) := rfl

theorem read_arrow (a : A ⟶ B) :
    readMap (R.map a) = Rewriting.Construction.Tower.Replacement.map (readMap a) := rfl

theorem read_unit (X : Full (theta 4)) :
    readMap (eta.app X) = Rewriting.Construction.Tower.Replacement.unit (read X) := rfl

theorem fibrant (X : Full (theta 4)) :
    letI := WeakUnits.Geometry.Sites.Recognition.model C
    IsFibrant (R.obj X) ∧ Cofibration (eta.app X) ∧ WeakEquivalence (eta.app X) :=
  WeakUnits.Geometry.Sites.Recognition.replacement presentation X

def stages (X : Full (theta 4)) : Choices (read (R.obj X)) := choices (read X)

theorem natural (a : A ⟶ B) : (stages A).Preserved (stages B) (readMap (R.map a)) :=
  Rewriting.Construction.Tower.Replacement.preserves (readMap a)

theorem carries (h : spaces 4 A) :
    spaces 4 (R.obj A) ∧ pointwise (theta 4) (eta.app A) :=
  ⟨((topTheta 4).agrees.objects _).mpr
    (Rewriting.Construction.Tower.Replacement.stable (((topTheta 4).agrees.objects _).mp h)),
    presentation.unit_weak h.1⟩

theorem extension (i : Index) :
    ∃ s : R ⋙ coyoneda.obj (op (simplicial (family i).src)) ⟶
        R ⋙ coyoneda.obj (op (simplicial (family i).dst)),
      s ≫ Functor.whiskerLeft R (coyoneda.map (transform (family i).inc).op) = 𝟙 _ := by
  unfold R
  rw [same]
  exact ⟨sectionMap C family local_gen i,split C family local_gen i⟩

end PrescribedFillers.Tower
end
end WeakUnits.Geometry.Sites
