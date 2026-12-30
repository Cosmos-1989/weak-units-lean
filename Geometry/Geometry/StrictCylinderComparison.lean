module
public import Geometry.MarkedUnitTransport

@[expose] public section

/-! # A natural isomorphism from the ordinary cylinder construction to the algebraic realization -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Standard
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Cells Cells.Native Cells.Native.Levels
open Categories (Base weak)
open Theta.Indexed (ComponentComparison InducesLabel recognition_iff)
open CategoryTheory.ObjectProperty (homMk)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
open Disks (globes)
open MarkedCompletion (completed prescribed label send)
open MarkedCompletion.GlobularCylinder (weakUnits marked)
open Ordinary (RelFun)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse)
open scoped WeakUnits.Geometry.RecursiveEnrichment
def cylinders : Source ⥤ ThetaModels :=
  Categories.functor (Enriched.toTower.follow (MarkedCompletion.GlobularCylinder.forward 4)).toFun

def liftIso {X Y : ThetaModels} (e : X.val.obj ≅ Y.val.obj) : X ≅ Y where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := ObjectProperty.hom_ext _ e.hom_inv_id
  inv_hom_id := ObjectProperty.hom_ext _ e.inv_hom_id

def cylinderIso : cylinders ≅ realization :=
  NatIso.ofComponents (fun A => liftIso (carrier (agrees A)))
    (fun {A B} f => ObjectProperty.hom_ext _
      (carrier_natural (agrees A) (agrees B) (marked (Enriched.toTower.map f))
        (FourNerve.marked f.property) rfl))

def cylindricalUnit : forget ⋙ Free.nerve ⟶ cylinders ⋙ toPure :=
  unit ≫ CategoryTheory.Functor.whiskerRight cylinderIso.inv toPure

private theorem map_label {P : Positive.Space (site 4)} {A D : Marking (globes 4) P} (p : A = D) :
    positiveMap ((Realization.insert D).pull (PureSite.incl 4)) ≫
      CategoryTheory.Functor.whiskerLeft (pureInclusion 4).op (carrier p).inv =
    positiveMap ((label A).pull (PureSite.incl 4)) := by
  subst D
  simp only [carrier, Iso.trans_inv, eqToIso.inv, eqToHom_refl, Category.id_comp]
  rfl

theorem is_label (A : Source) :
    cylindricalUnit.app A =
      positiveMap ((label (weakUnits (Enriched.toTower.obj A.val))).pull (PureSite.incl 4)) :=
  map_label (agrees A)

theorem is_weak {X Y : ThetaModels} (e : X ≅ Y) :
    weak (thetaModels 4) e.hom :=
  MarkedCompletion.Families.pointwise_iso
    (show X.val.obj ≅ Y.val.obj from
      ⟨e.hom.hom,e.inv.hom,congrArg (fun p => p.hom) e.hom_inv_id,
       congrArg (fun p => p.hom) e.inv_hom_id⟩)

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Standard
