module
public import Geometry.StrictSetSite
public import Geometry.MathlibSubdomains
public import WeakUnits.PureLocalPair

@[expose] public section

/-! # Yoneda diagrams indexed by all new presentations, with the selected subfunctors -/
namespace WeakUnits.Geometry.Sites.PresentationColimits
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment
open CollapseQuotient (Presheaves data)
open FullComparison (asFunctor)
variable {C : Theta.Cat} {P Q : SetPre C} {B D : Part P}

abbrev Index (B : Part P) := Categories.Object (Attachment.index B)

def source (B : Part P) : Index B ⥤ Shape C where
  obj i := i.val.src
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev shapes (B : Part P) := source B ⋙ CategoryTheory.yoneda

def write (u : Site.NatMap P Q) : asFunctor P ⟶ asFunctor Q where
  app _ := TypeCat.ofHom u.app
  naturality _ _ f := by ext a; exact u.natural f.unop a

def arrows (P : SetPre C) (Q : Presheaves C) :
    (asFunctor P ⟶ Q) ≃ Site.NatMap P (data Q) where
  toFun f := {
    app := fun t => f.app _ t
    natural := fun g t => ConcreteCategory.congr_hom
      (f.naturality (Quiver.Hom.op (show (show Shape C from _) ⟶
        (show Shape C from _) from g))) t }
  invFun f := {
    app := fun _ => TypeCat.ofHom f.app
    naturality := fun _ _ g => by ext t; exact f.natural g.unop t }
  left_inv _ := rfl
  right_inv _ := rfl

def parts (B D : Part P) : Index B ⥤ Presheaves C where
  obj i := (ProperFaces.domain (cut D i.val.label)).toFunctor
  map f := write (LocalPair.partMap D f)
  map_id i := by ext x a; exact Subtype.ext (C.right _)
  map_comp f g := by ext x a; exact Subtype.ext (C.assoc _ _ _).symm

def inclusions (B D : Part P) : parts B D ⟶ shapes B where
  app i := (ProperFaces.domain (cut D i.val.label)).ι
  naturality _ _ _ := rfl

end
end WeakUnits.Geometry.Sites.PresentationColimits
