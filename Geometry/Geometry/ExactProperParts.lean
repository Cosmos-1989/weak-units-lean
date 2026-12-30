module
public import Geometry.PresentationPartColimit

@[expose] public section

/-! # The diagram of the actual proper subfunctors on a presentation category -/
namespace WeakUnits.Geometry.Sites.PresentationColimits
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment
open CollapseQuotient (Presheaves data)
open FullComparison (asFunctor)
variable {C : Theta.Cat} {P Q : SetPre C} {B D : Part P}
namespace ProperParts
variable (S : Support C) (B D : Part P) (h : ∀ i : Fresh B, cut D i.label = S.proper i.src)

def component (i : Index B) : (parts B D).obj i ≅ (ProperFaces.J S i.val.src).toFunctor :=
  eqToIso (congrArg (fun X => (ProperFaces.domain X).toFunctor) (h i.val))

def diagram : Index B ⥤ Presheaves C :=
  (parts B D).copyObj _ (component S B D h)

def identified : diagram S B D h ≅ parts B D :=
  ((parts B D).isoCopyObj _ (component S B D h)).symm

def toShapes : diagram S B D h ⟶ shapes B :=
  (identified S B D h).hom ≫ inclusions B D

private theorem sub_leg {z : C.Obj} {X Y : Part (yo (C := C) z)} (e : X = Y) :
    (eqToIso (congrArg (fun U => (ProperFaces.domain U).toFunctor) e)).inv ≫
      (ProperFaces.domain X).ι = (ProperFaces.domain Y).ι := by
  cases e
  exact Category.id_comp _

theorem leg (i : Index B) :
    (toShapes S B D h).app i = (ProperFaces.J S i.val.src).ι :=
  sub_leg (h i.val)

def cocone : Cocone (diagram S B D h) :=
  (Cocone.precompose (identified S B D h).hom).obj (partialCocone B D)

def colimit : IsColimit (cocone S B D h) :=
  (IsColimit.precomposeHomEquiv (identified S B D h) _).symm (partColimit _ _)

theorem over_shapes (i : Index B) :
    (cocone S B D h).ι.app i ≫ write (LocalPair.over B D).embed =
      (toShapes S B D h).app i ≫ (collected B).ι.app i := rfl

end ProperParts
end
end WeakUnits.Geometry.Sites.PresentationColimits
