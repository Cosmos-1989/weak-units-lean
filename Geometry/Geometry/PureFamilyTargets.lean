module
public import Geometry.PureFamilySections
public import Geometry.UnaugmentedDiagrams
public import Geometry.PositiveRepresentatives

@[expose] public section

/-! # The right extension property in the localization of pure diagrams -/
namespace WeakUnits.Geometry.Sites.PureAmbient.Families
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {J : Type} [Category.{0} J]
    {A B Z : J ⥤ PositiveDiagram W}
scoped instance mult (J : Type) [Category.{0} J] (W : Wide I) :
    (weak (family J W)).IsMultiplicative where
  id_mem X x := (weak (diagrams W)).id_mem (obj (X.val.obj x))
  comp_mem f g a b x := (weak (diagrams W)).comp_mem
    (X := obj _) (Y := obj _) (Z := obj _) (f.app x) (g.app x) (a x) (b x)

theorem retract_weak (f : A ⟶ B) :
    (family J W).weak (retract f) :=
  fun x => (weak_iff ((retract f).app x)).mpr fun t =>
    Pasting.KanTest.of_equiv
      (Pasting.MappingCylinder.project_equiv ((readPositiveMap (f.app x)).val t))

theorem front_weak (f : A ⟶ B) (w : (family J W).weak f) :
    (family J W).weak (front f) := by
  intro x
  apply (weak_iff ((front f).app x)).mpr
  intro t
  let g := readPositiveMap (f.app x)
  intro K k
  exact Pasting.KanTest.cancel_right (f := g.front.val t) (g := g.retract.val t)
    ((weak_iff ((retract f).app x)).mp (retract_weak f x) t)
    ((weak_iff (f.app x)).mp (w x) t) k

/-- The extension is simultaneous at every object. Only the
extension property of the target as a diagram is used. -/
theorem target (h : Diagrams.PositiveFibrant Z) :
    Relative.LocalTarget (family J W) Z := by
  intro X Y f w b
  obtain ⟨j,e⟩ := h (front f) (mono_front f) (front_weak f w) b
  exact ⟨back f ≫ j,(Relative.descend (C := family J W) f (front f) (back f)
    (retract f) (retract_weak f) (front_retract f) (back_retract f) j).trans
      (congrArg (family J W).embed.map e)⟩

end
end WeakUnits.Geometry.Sites.PureAmbient.Families
