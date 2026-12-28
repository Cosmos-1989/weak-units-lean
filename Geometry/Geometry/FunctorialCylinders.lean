module
public import Geometry.CompletedCylinders

@[expose] public section

/-! # Naturality of the comparison from completed cylinder pushouts -/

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

variable {A} (h : Marking.Hom A D)

def rawMap : raw A ⟶ raw D := Change.send (h.send (Forms.thetaForms n))

def send : completed A ⟶ completed D :=
  (Presented.completeTheta n).replacement.map (rawMap h)

def leftKan : simplicial ((Forms.thetaForms n).lan P) ⟶ simplicial ((Forms.thetaForms n).lan Q) :=
  transform ((Forms.thetaForms n).map h.map)

theorem along_lan : enter A ≫ rawMap h = leftKan h ≫ enter D :=
  Change.along_old (h.send (Forms.thetaForms n))

theorem along_cylinders :
    rawMap h ≫ (presentation (marks D)).hom =
      (presentation (marks A)).hom ≫ transform (h.push (Forms.thetaForms n)) :=
  Change.natural (h.send (Forms.thetaForms n))

theorem natural : send h ≫ (iso D).hom = (iso A).hom ≫ transform (Realization.send h) := by
  let L := (Presented.completeTheta n).replacement
  have e := congrArg L.map (along_cylinders h)
  erw [Functor.map_comp,Functor.map_comp] at e
  exact e

theorem natural_unit : unit A ≫ send h = leftKan h ≫ unit D := by
  have e : rawMap h ≫ completeMap D = completeMap A ≫ send h :=
    (Presented.completeTheta n).unit.naturality _
  unfold unit
  rw [Category.assoc,← e,← Category.assoc,along_lan,Category.assoc]

theorem send_id (A : Marking (globes n) P) :
    send (Marking.Hom.unit A) = 𝟙 (completed A) := by
  apply (cancel_mono (iso A).hom).mp
  rw [natural,Realization.send_unit,Category.id_comp]
  exact read_injective rfl

theorem send_comp (k : Marking.Hom D E) :
    send (h.seq k) = send h ≫ send k := by
  apply (cancel_mono (iso E).hom).mp
  rw [natural,Realization.send_comp,Category.assoc,natural,← Category.assoc (send h),
    natural,Category.assoc]
  exact read_injective rfl

end MarkedCompletion
end
end WeakUnits.Geometry.Sites
