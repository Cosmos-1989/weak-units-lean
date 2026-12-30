module
public import Geometry.ActiveChartTransport

@[expose] public section

/-! # Restriction to the full subcategory of proper presentations -/
namespace WeakUnits.Geometry.Subdivision.Labelled
open CategoryTheory ObjectProperty
open Theta Theta.Site Theta.Collapse Theta.NerveStep
noncomputable section
variable {n : ℕ} {X Y : SetPre (theta n)} {f : NatMap X Y}
    (h : Pulls f) (r : X.obj (topGlobe n).obj)
def sendProper : Punctured X r ⥤ Punctured Y (f.app r) where
  obj p := ⟨(send h r).obj p.obj,p.property⟩
  map u := homMk ((send h r).map u.hom)

def takeProper : Punctured Y (f.app r) ⥤ Punctured X r where
  obj p := ⟨(takeBack h r).obj p.obj,p.property⟩
  map u := homMk ((takeBack h r).map u.hom)

def reindexProper (k : Fibre.Rigid X r) :
    IsoCat (Punctured X r) (Punctured Y (f.app r)) where
  functor := sendProper h r
  inverse := takeProper h r
  unit_eq := CategoryTheory.Functor.ext
    (fun p => ObjectProperty.FullSubcategory.ext (congrArg Labelled.mk (Lift.left h p.obj.data).symm))
    fun _ _ _ => ObjectProperty.hom_ext _ (unique k _ _)
  counit_eq := CategoryTheory.Functor.ext
    (fun p => ObjectProperty.FullSubcategory.ext (congrArg Labelled.mk (Lift.right h p.obj.data)))
    fun _ _ _ => ObjectProperty.hom_ext _ (unique ((Lift.rigid r h).mp k) _ _)

theorem commutes :
    sendProper h r ⋙ (proper Y (f.app r)).ι = (proper X r).ι ⋙ send h r := rfl

theorem commutes_back :
    takeProper h r ⋙ (proper X r).ι = (proper Y (f.app r)).ι ⋙ takeBack h r := rfl

end
end WeakUnits.Geometry.Subdivision.Labelled
