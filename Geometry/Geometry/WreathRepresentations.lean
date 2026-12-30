module
public import Geometry.WreathFullTarget
public import Geometry.PresheafPaths

@[expose] public section

/-! # The chosen strict representatives on ordinary simplicial presheaves -/
namespace WeakUnits.Geometry.Localization.Wreath
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Theta.Direct (spaces space_laws space_ids backward)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels theta_description intrinsic chooseIntrinsic)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells

open Sites (pointwise SinglePath maps same)
open Cells.Native.FourNerve (Recursive)

abbrev model (X : (thetaModels 4).Obj) := backward.obj ((extract 4).obj X)
variable (F : RelFun Algebraic.source (spaces 4))
abbrev value (X : (thetaModels 4).Obj) := ((ambientOf F).obj (model X)).obj

/-- This comparison uses actual simplicial natural transformations. Each
of the four homotopies is one map out of the tensor with the standard
one-simplex, with equality at both ends. -/
theorem natural_representatives (h : DiagramInverses F backward) :
    ∃ (p : ∀ X : (thetaModels 4).Obj, value F X ⟶ X.obj)
      (q : ∀ X : (thetaModels 4).Obj, X.obj ⟶ value F X),
      (∀ X, Recursive (model X).val ∧ pointwise _ (p X) ∧ pointwise _ (q X) ∧
        SinglePath (p X ≫ q X) (𝟙 _) ∧ SinglePath (q X ≫ p X) (𝟙 _)) ∧
      ∀ {X Y} (f : (thetaModels 4).Hom X Y),
        SinglePath (((ambientOf F).map (chooseIntrinsic.map f)).hom ≫ p Y) (p X ≫ f.hom) ∧
        SinglePath (f.hom ≫ q Y) (q X ≫ ((ambientOf F).map (chooseIntrinsic.map f)).hom) := by
  obtain ⟨u,v,e,t⟩ := Theta.Direct.families h.2
  refine ⟨fun X => maps _ _ (u.val ((extract 4).obj X)),
    fun X => maps _ _ (v.val ((extract 4).obj X)),?_,?_⟩
  · intro X
    have h := e ((extract 4).obj X)
    have k := t ((extract 4).obj X)
    have l : Sites.Fibrant (value F X) := ((ambientOf F).obj (model X)).property.1
    have r : Sites.Fibrant X.obj := X.property.1.1
    have eqs : Sites.Inverse (maps (value F X) X.obj (u.val ((extract 4).obj X)))
        (maps X.obj (value F X) (v.val ((extract 4).obj X))) := ⟨same.mpr h,same.mpr k⟩
    exact ⟨(model X).property.recursive,eqs.pointwise,Sites.Inverse.pointwise ⟨eqs.2,eqs.1⟩,
      SinglePath.of_component l eqs.1,SinglePath.of_component r eqs.2⟩
  intro X Y f
  have a := u.natural ((extract 4).map f)
  have b := v.natural ((extract 4).map f)
  exact ⟨SinglePath.of_component Y.property.1.1 (same.mpr a),
    SinglePath.of_component ((ambientOf F).obj (model Y)).property.1 (same.mpr b)⟩

end
end WeakUnits.Geometry.Localization.Wreath
