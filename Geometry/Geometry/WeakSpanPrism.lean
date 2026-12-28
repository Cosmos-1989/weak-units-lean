module
public import Geometry.SpanComparisons
public import Mathlib.CategoryTheory.Category.ULift

@[expose] public section

/-! # Inverting a strict natural span in any quasicategorical target -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Ordinary (Relative RelFun)
open Categories (Base weak)
open WeakUnits.Geometry.Localization (original marked cylinderMap cylinder_start cylinder_end cylinder_arrow)
open SimplicialHo (Related)
open Joyal.Prism (Good atPoint endAt)
attribute [local instance] CategoryTheory.uliftCategory
variable {C : Relative.{1,0}} {X : SSet.{1}} {u : original C ⟶ X}

abbrev indexNerve (J : Type) [Category.{0} J] := CategoryTheory.nerve (ULift.{1} J)

def diagramMap (A : J ⥤ Base C) : indexNerve J ⟶ original C :=
  CategoryTheory.nerveMap (CategoryTheory.ULift.downFunctor ⋙ A)

theorem WeakLeg.related [X.Quasicategory] {A B : J ⥤ Base C}
    (h : WeakLeg A B) (v : Joyal.Marked.Inverts (marked C) u) :
    Related (diagramMap A ≫ u) (diagramMap B ≫ u) := by
  obtain ⟨t,w⟩ := h
  let s := Functor.whiskerLeft (CategoryTheory.ULift.downFunctor : ULift.{1} J ⥤ J) t
  have k : Good (cylinderMap s ≫ u) := by
    intro y
    obtain ⟨x,rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective y
    have e : atPoint (cylinderMap s ≫ u) (CategoryTheory.nerveEquiv.symm x) =
        u.app (op ⦋1⦌) (ComposableArrows.mk₁ (s.app x)) :=
      congrArg (u.app (op ⦋1⦌)) (cylinder_arrow s x)
    rw [e]
    exact v _ (w x.down)
  have r := Joyal.Inv.related _ k
  rw [← Category.assoc,← Category.assoc,cylinder_start,cylinder_end] at r
  exact r

theorem WeakSpan.related [X.Quasicategory] {A : Fin 2 → J ⥤ Base C}
    (h : WeakSpan A) (v : Joyal.Marked.Inverts (marked C) u) :
    Related (diagramMap (A 0) ≫ u) (diagramMap (A 1) ≫ u) := by
  obtain ⟨M,s⟩ := h
  have r (j) := WeakLeg.related (A := M) (B := A j) (s j) v
  exact Joyal.Image.join (r 0).symm (r 1)

end
end WeakUnits.Geometry.Sites.Diagrams
