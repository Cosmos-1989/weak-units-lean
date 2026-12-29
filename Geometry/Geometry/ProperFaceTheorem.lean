module
public import Geometry.FaceNervePresheaf
public import Geometry.InertPastingFamilies
public import Geometry.YonedaBinaryMap

@[expose] public section

/-! # Segal equivalence for the Yoneda inclusion on the full site -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Support Theta.Support.Boundary
namespace ProperFaces
variable {C : Theta.Cat} {S : Support C} {z : C.Obj}

open Theta.Positive Presented

abbrev arrowOf (A : Part (yo (C := C) z)) :
    (domain A).toFunctor ⋙ Inert.discreteValues ⟶
      CategoryTheory.yoneda.obj (shape (C := C) z) ⋙ Inert.discreteValues :=
  CategoryTheory.Functor.whiskerRight (domain A).ι Inert.discreteValues

theorem augmentation_square (D : Cover S z) :
    projection D ≫ arrowOf D.total = transform (Boundary.evaluation D) := rfl

theorem bar_triangle (ng : ¬ S.globe z) :
    transform (barMap ng) ≫ projection (allFaces S z) ≫ arrowOf (S.proper z) =
      projection (faceCores ng) ≫ arrowOf (S.core z) := rfl

variable {n : ℕ} {t : (theta n).Obj}

theorem compare_bars (h : ¬ (thetaSystem n).globe t) :
    PastingStep.Tested (transform (barMap h)) :=
  PastingStep.tested (Boundary.bar_tested h)

/-- Both augmentations are objectwise equivalences. The actual subfunctor
inclusion and the map on the two simplicial replacements invert under
both localizations. The proper part also admits relative extensions for
every simplicial monomorphism after resolving the target. -/
theorem lemma_5_1 (h : ¬ (thetaSystem n).globe t) :
    pointwise _ (projection (allFaces (thetaSystem n) t)) ∧
    pointwise _ (projection (faceCores h)) ∧
    PastingStep.Tested (transform (barMap h)) ∧
    PastingStep.Tested (arrowOf ((thetaSystem n).proper t)) ∧
    ∀ T : Full (theta n), Right.segal (Inert.outer T) →
      Inert.Extends (arrowOf ((thetaSystem n).proper t)) (Inert.replace T) := by
  have u : PastingStep.Tested (arrowOf ((thetaSystem n).proper t)) :=
    PastingStep.tested (Boundary.tested h)
  exact ⟨weak _,weak _,compare_bars h,u,fun T k => (Inert.derived u k).2⟩

theorem from_inert (h : ¬ (thetaSystem n).globe t)
    (T : Full (theta n)) (k : Sites.Fibrant T) (s : Right.segal (Inert.outer T)) :
    Small.Trivial (pre (arrowOf ((thetaSystem n).proper t)) T) ∧
    Inert.Extends (arrowOf ((thetaSystem n).proper t)) T :=
  Inert.direct (lemma_5_1 h).2.2.2.1 k s

end ProperFaces
end
end WeakUnits.Geometry.Sites
