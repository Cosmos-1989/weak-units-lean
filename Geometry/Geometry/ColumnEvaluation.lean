module
public import Geometry.StrictShapeInclusion
public import WeakUnits.StrictPanel

@[expose] public section

/-! # Natural transformations between column nerves are strict enriched functors -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

def package {C : Theta.Cat} (K : SetPre C) : Presheaves C where
  obj x := K.obj x.unop
  map f := TypeCat.ofHom (K.res f.unop)
  map_id _ := by ext s; exact K.ident s
  map_comp f g := by ext s; exact (K.comp g.unop f.unop s).symm

variable (P : Tests V n)

def columnFunctor : Base (StrictTower.next V) ⥤ Presheaves (theta (n+1)) where
  obj A := package (P.columns A.val).nerve
  map f := (maps _ _).symm (P.send f).nerve
  map_id X := by ext x s; exact P.nerve_id s
  map_comp f g := by ext x s; exact P.nerve_comp f g s

def columnValues (A : Base (StrictTower.next V)) (R : Theta.Shape (theta n)) :
    ((columnFunctor P).obj A).obj (op R) ≃ P.Path A.val R where
  toFun := P.path
  invFun := P.panel
  left_inv := P.panel_path
  right_inv := P.path_panel

theorem columnValues_map {A B : Base (StrictTower.next V)} (F : A ⟶ B)
    (R : Theta.Shape (theta n)) (s : ((columnFunctor P).obj A).obj (op R)) :
    columnValues P B R (((columnFunctor P).map F).app _ s) =
      P.applyPath F (columnValues P A R s) :=
  P.path_apply F s

def columnFull (h : P.Dense) : (columnFunctor P).FullyFaithful where
  preimage f := P.decode h (maps _ _ f)
  map_preimage _ := (maps _ _).injective (P.encode_decode h _)
  preimage_map f := P.decode_encode h f

end
end WeakUnits.Geometry.Unital
