module
public import Geometry.RelativeFunctorCategory

@[expose] public section

/-! # Postcomposition, markings and strict restriction on relative functor categories -/

namespace WeakUnits.Geometry.Localization.Diagrams
open CategoryTheory Opposite Categories
open scoped Simplicial
open Ordinary (Relative RelFun DiagramInverses SingleRefinement LocalizedInverses)
open Rezk.Kan (RelativeIso)
open Sites.Diagrams (sourceData sourceFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {I : Relative.{0,0}} {C D E : Relative.{1,0}}

variable {W : MorphismProperty J}

def applyTo (W : MorphismProperty J) (F : RelFun C D) : RelFun (relative W C) (relative W D) :=
  ((parse W C).follow (Ordinary.Diagrams.post (shape W) F)).follow (write W D)

theorem on_models (F : RelFun C D) (A : Models W C) :
    ((applyTo W F).obj A : Models W D).obj = A.obj ⋙ functor F.toFun := rfl

abbrev diagram (W : MorphismProperty J) (D : Relative.{1,0})
    (A : (relative W D).Obj) : Models W D := A

theorem on_transformations (F : RelFun C D) {A B : Models W C} (f : A ⟶ B) :
    ((applyTo W F).map (a := A) (b := B) f :
      diagram W D ((applyTo W F).obj A) ⟶ diagram W D ((applyTo W F).obj B)).hom =
        Functor.whiskerRight f.hom (functor F.toFun) := rfl

theorem apply_identity (W : MorphismProperty J) (C : Relative.{1,0}) :
    applyTo W (RelFun.identity C) = RelFun.identity (relative W C) := rfl

theorem apply_comp (W : MorphismProperty J) (F : RelFun C D) (G : RelFun D E) :
    applyTo W (F.follow G) = (applyTo W F).follow (applyTo W G) := rfl

variable {K : Type} [Category.{0} K] {V : MorphismProperty K}

def indexMap (R : K ⥤ J) (h : ∀ ⦃x y⦄ (f : x ⟶ y), V f → W (R.map f)) :
    RelFun (shape V) (shape W) where
  obj x := R.obj x
  map f := R.map f
  one x := R.map_id x
  mul f g := R.map_comp f g
  weak f t := h f t

def restrict (C : Relative.{1,0}) (R : K ⥤ J)
    (h : ∀ ⦃x y⦄ (f : x ⟶ y), V f → W (R.map f)) :
    RelFun (relative W C) (relative V C) :=
  ((parse W C).follow (Ordinary.Diagrams.pre C (indexMap R h))).follow (write V C)

theorem restrict_objects (R : K ⥤ J) (h : ∀ ⦃x y⦄ (f : x ⟶ y), V f → W (R.map f))
    (A : Models W C) :
    ((restrict C R h).obj A : Models V C).obj = R ⋙ A.obj := rfl

theorem change_index (F : RelFun C D) (R : K ⥤ J)
    (h : ∀ ⦃x y⦄ (f : x ⟶ y), V f → W (R.map f)) :
    (restrict C R h).follow (applyTo V F) = (applyTo W F).follow (restrict D R h) := rfl

end
end WeakUnits.Geometry.Localization.Diagrams
