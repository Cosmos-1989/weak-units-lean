module
public import Geometry.PositiveAmbientTargets
public import WeakUnits.FunctorialPositiveCylinder

@[expose] public section

/-! # Cylinders indexed by an arbitrary small category -/
namespace WeakUnits.Geometry.Sites.PureAmbient.Families
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {J : Type} [Category.{0} J]
    {A B Z : J ⥤ PositiveDiagram W}
def family (J : Type) [Category.{0} J] (W : Wide I) : Relative.{1,0} where
  toCategory := Categories.read (J ⥤ PositiveDiagram W)
  weak f := ∀ x t, Small.weak ((f.app x).app t)

def point (W : Wide I) (x : J) : RelFun (family J W) (diagrams W) where
  obj F := F.obj x
  map f := f.app x
  one _ := rfl
  mul _ _ := rfl
  weak _ k := k x

abbrev atObj (A : J ⥤ PositiveDiagram W) : Base (family J W) := ⟨A⟩

theorem square (f : A ⟶ B) {x y : J} (a : x ⟶ y) :
    (readPositiveMap (A.map a)).seq (readPositiveMap (f.app y)) =
      (readPositiveMap (f.app x)).seq (readPositiveMap (B.map a)) :=
  congrArg readPositiveMap (f.naturality a)

/-- The cylinder over the natural transformation, with its genuine
transition maps in the indexing category. -/
def cylinder (f : A ⟶ B) : J ⥤ PositiveDiagram W where
  obj x := positive (readPositiveMap (f.app x)).tubeDiagram
  map a := positiveMap (Mor.tubeAlong _ _ (square f a))
  map_id x := by
    apply NatTrans.ext
    funext t
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨z | ⟨s,v⟩⟩
    · change Pasting.MappingCylinder.cap _ (((readPositiveMap (B.map (𝟙 x))).val t.unop).app z) = _
      rw [B.map_id]
      rfl
    change Pasting.MappingCylinder.tube _ (((readPositiveMap (A.map (𝟙 x))).val t.unop).app s) v = _
    rw [A.map_id]
    rfl
  map_comp a b := by
    have h := square f (a ≫ b)
    rw [A.map_comp, B.map_comp] at h
    convert congrArg positiveMap (Mor.tube_comp _ _ (square f a) _ _ (square f b) h) using 1
    · unfold Mor.tubeAlong
      simp only [Functor.map_comp]
      rfl
    · rfl

end
end WeakUnits.Geometry.Sites.PureAmbient.Families
