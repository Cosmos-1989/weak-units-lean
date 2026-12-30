module
public import Geometry.PositiveAmbientTargets

@[expose] public section

/-! # Realizing a specified localized arrow on the actual positive diagrams -/
namespace WeakUnits.Geometry.Sites.PureAmbient
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {A B Z : PositiveDiagram W}
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
variable {X : SSet.{1}} {i : original (diagrams W) ⟶ X}
abbrev obj (A : PositiveDiagram W) : Base (diagrams W) := ⟨A⟩

/-- This is any presentation of the ambient localization. No
positive Segal or completeness assumptions occur in this criterion. -/
theorem represents (h : IsLocalization (marked (diagrams W)) i)
    (t : Inert.Injective Z)
    (e : (chosenHo i).obj (obj A) ⟶ (chosenHo i).obj (obj Z)) :
    ∃ f : A ⟶ Z, (chosenHo i).map (X := obj A) (Y := obj Z) f = e :=
  Targets.represents h (target t) e

theorem realize_iso (h : IsLocalization (marked (diagrams W)) i)
    (t : Inert.Injective Z)
    (e : (chosenHo i).obj (obj A) ≅ (chosenHo i).obj (obj Z)) :
    ∃ f : A ⟶ Z, (∀ x, Small.weak (f.app x)) ∧
      (chosenHo i).map (X := obj A) (Y := obj Z) f = e.hom :=
  Targets.realize_iso h (saturated W) (target t) e

theorem iso_iff (h : IsLocalization (marked (diagrams W)) i)
    (t : Inert.Injective Z) :
    Nonempty ((chosenHo i).obj (obj A) ≅ (chosenHo i).obj (obj Z)) ↔
      ∃ f : A ⟶ Z, ∀ x, Small.weak (f.app x) :=
  Targets.iso_iff h (saturated W) (target t)

end
end WeakUnits.Geometry.Sites.PureAmbient
