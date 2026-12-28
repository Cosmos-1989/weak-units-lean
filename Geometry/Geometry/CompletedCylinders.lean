module
public import Geometry.CylinderChange
public import Geometry.MarkedComparison

@[expose] public section

/-! # Completion of the ordinary pushout and its comparison to marked realization -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site


open Theta.Positive
namespace MarkedCompletion
open Cylinders
open Disks (globes)
variable {n : ℕ} {P Q R : Positive.Space (site n)}
    (A : Marking (globes n) P) {D : Marking (globes n) Q} {E : Marking (globes n) R}

abbrev marks := A.image (Forms.thetaForms n)
abbrev raw := Change.source (marks A)
abbrev completed := (Presented.completeTheta n).replacement.obj (raw A)
abbrev prescribed := simplicial (Realization.realize A)

def iso : completed A ≅ prescribed A :=
  (Presented.completeTheta n).replacement.mapIso (presentation (marks A))

def enter : simplicial ((Forms.thetaForms n).lan P) ⟶ raw A := pushout.inl _ _
def completeMap : raw A ⟶ completed A := (Presented.completeTheta n).unit.app (raw A)
def unit : simplicial ((Forms.thetaForms n).lan P) ⟶ completed A := enter A ≫ completeMap A

theorem steps :
    completeMap A ≫ (iso A).hom =
      (presentation (marks A)).hom ≫ transform (Realization.Completion.unit (Realization.object A)) :=
  ((Presented.completeTheta n).unit.naturality (presentation (marks A)).hom).symm

theorem original_leg : enter A ≫ (presentation (marks A)).hom = transform (marks A).inclusion :=
  along_original (marks A)

theorem together :
    unit A ≫ (iso A).hom =
      transform (marks A).inclusion ≫ transform (Realization.Completion.unit (Realization.object A)) := by
  rw [unit,Category.assoc,steps]
  erw [← Category.assoc,original_leg]
  rfl

theorem enters : CategoryTheory.Mono (enter A) := by
  have : CategoryTheory.Mono (enter A ≫ (presentation (marks A)).hom) := by
    rw [original_leg]
    exact inclusion_mono _
  exact mono_of_mono (enter A) (presentation (marks A)).hom

theorem completes : CategoryTheory.Mono (completeMap A) := (Presented.completeTheta n).unit_mono _
theorem mono : CategoryTheory.Mono (unit A) := by
  have := enters A
  have := completes A
  unfold unit
  infer_instance

theorem complete : Complete (completed A) :=
  (Presented.completeTheta n).replaced _

theorem universal {T : Full (theta n)} (k : Complete T) :
    Small.Trivial (pre (completeMap A) T) :=
  (Presented.completeTheta n).universal _ k

theorem formula : Formula (marks A) := Cylinders.formula (marks A)

end MarkedCompletion
end
end WeakUnits.Geometry.Sites
