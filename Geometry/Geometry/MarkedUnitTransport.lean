module
public import Geometry.AlgebraicNerveUnit
public import Geometry.CompleteSmallFamilies

@[expose] public section

/-! # Transport of the cylinder isomorphism with its specified labelling -/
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
variable {n : ℕ} {P Q : Positive.Space (site n)}
    {A D : Marking (globes n) P} {B E : Marking (globes n) Q}

def carrier (p : A = D) : completed A ≅ prescribed D :=
  MarkedCompletion.iso A ≪≫ eqToIso (congrArg prescribed p)

theorem carrier_natural (p : A = D) (q : B = E)
    (u : Marking.Hom A B) (v : Marking.Hom D E) (k : u.map = v.map) :
    send u ≫ (carrier q).hom = (carrier p).hom ≫ transform (Realization.send v) := by
  subst D
  subst E
  have r : u = v := Marking.Hom.ext k
  subst v
  simpa only [carrier, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
    using MarkedCompletion.natural u

theorem carrier_label (p : A = D) :
    (Realization.insert D).seq (Positive.arrow (site n) (readMap (carrier p).inv)) = label A := by
  subst D
  simp only [carrier, Iso.trans_inv, eqToIso.inv, eqToHom_refl, Category.id_comp]
  rfl

theorem agrees (A : Source) :
    weakUnits (Enriched.toTower.obj A.val) = FourNerve.marks A.val.val :=
  A.val.property.recursive.marks

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Standard
