module
public import Geometry.CylinderSectionArrows

@[expose] public section

/-! # Lemma 13.1 on the actual category of fibrant models, with the cylinder as realization -/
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
open Ordinary (RelFun Leg)
open Rewriting.Construction.Tower.Replacement (Q)
open Rewriting.Construction.Tower.Replacement
open Cells.Native
variable {D E : Target ⥤ Ambient} {x y : Target}

abbrev sectionOnCells := WeakUnits.Geometry.Localization.ByCylinders.choose

theorem detects_section : Tamsamani.DetectsWeak sectionOnCells :=
  fun f => ⟨fun h => (Sites.detects_choose f).mp
    (CellModel.iso.reflects (Sites.choose.map f) h),sectionOnCells.weak f⟩

/-- Each term still lies in the model category of the paper. The inverse
identities are in the components of the enriched morphism spaces. -/
structure Comparison (e : D ⟶ E) : Prop where
  source : ∀ X, spaces 4 (D.obj X)
  target : ∀ X, spaces 4 (E.obj X)
  point : ∀ X, pointwise _ (e.app X)

theorem Comparison.inverts {e : D ⟶ E} (h : Comparison e) (X : Target) :
    ∃ k, Inverse (e.app X) k :=
  (pointwise_iff_inverse (h.source X).1.1 (h.target X).1.1 _).mp (h.point X)

theorem Comparison.weak {e : D ⟶ E} (h : Comparison e) (P : Presented (theta 4)) (X : Target) :
    letI := Recognition.model P
    WeakEquivalence (e.app X) :=
  (Recognition.equivalences P _).mpr (P.inverts_pointwise _ (h.point X))

theorem comparison_of_leg {F G : RelFun W W} (c : Leg (Ordinary.restrict F (fun _ => True))
    (Ordinary.restrict G (fun _ => True))) : Comparison (comparison c) :=
  ⟨closed F,closed G,compare_weak c⟩

theorem promote_weak : Comparison promote :=
  ⟨fun X => X.property,fun X => (carries X.property).1,fun X => (carries X.property).2⟩

theorem lemma_13_1 :
    Tamsamani.DetectsWeak sectionOnCells ∧ Comparison promote ∧ Comparison toMarked ∧
    Comparison fromMiddle ∧ Comparison toSelected ∧ Comparison fromRealised ∧
    Comparison fromCylinder :=
  ⟨detects_section,promote_weak,comparison_of_leg third,comparison_of_leg second,
    comparison_of_leg first,
    ⟨spectrum prescribed,closed Rewriting.Construction.Tower.Replacement.realization,
      fromRealised_weak⟩,⟨spectrum overCells,spectrum prescribed,cylinder_weak⟩⟩

end PrescribedFillers.Tower
end
end WeakUnits.Geometry.Sites
