module
public import Geometry.ActivePresentations
public import WeakUnits.LiftedOrders

@[expose] public section

/-! # The isomorphism of presentation categories lies over the shape category -/
namespace WeakUnits.Geometry.Subdivision.Labelled
open CategoryTheory ObjectProperty
open Theta Theta.Site Theta.Collapse Theta.NerveStep
noncomputable section
variable {n : ℕ} {X Y : SetPre (theta n)} {f : NatMap X Y}
    (h : Pulls f) (r : X.obj (topGlobe n).obj)
def send : Labelled X r ⥤ Labelled Y (f.app r) where
  obj p := ⟨Lift.push h p.data⟩
  map u := ⟨u.val,u.property.1,(Lift.along h u.property.1).mpr u.property.2⟩

def takeBack : Labelled Y (f.app r) ⥤ Labelled X r where
  obj q := ⟨Lift.back h q.data⟩
  map u := ⟨u.val,u.property.1,Lift.back_along h u.property.1 u.property.2⟩

def reindex (k : Fibre.Rigid X r) : IsoCat (Labelled X r) (Labelled Y (f.app r)) where
  functor := send h r
  inverse := takeBack h r
  unit_eq := CategoryTheory.Functor.ext
    (fun p => congrArg Labelled.mk (Lift.left h p.data).symm) fun _ _ _ => unique k _ _
  counit_eq := CategoryTheory.Functor.ext
    (fun p => congrArg Labelled.mk (Lift.right h p.data)) fun _ _ _ =>
      unique ((Lift.rigid r h).mp k) _ _

theorem domain : send h r ⋙ shape Y (f.app r) = shape X r := rfl

theorem domain_back : takeBack h r ⋙ shape X r = shape Y (f.app r) := rfl

theorem labelled (p : Labelled X r) :
    ((send h r).obj p).data.label = f.app p.data.label := rfl

end
end WeakUnits.Geometry.Subdivision.Labelled
