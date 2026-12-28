module
public import Geometry.UniversalComparison
public import Geometry.StandardComparisons
public import WeakUnits.WreathRepresentatives

@[expose] public section

/-! # From the independent wreath tests to the universal properties of both localizations -/

namespace WeakUnits.Geometry.Localization.Wreath
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section

open Ordinary (Relative RelFun DiagramInverses)
open Theta.Direct (spaces space_laws space_ids backward)
open scoped WeakUnits.Geometry.Strings

scoped instance (n : ℕ) : (weak (spaces n)).IsMultiplicative :=
  Strings.multiplicative (space_laws n) (space_ids n)

theorem comparison : Comparison Theta.Direct.forward backward :=
  compared (Strings.both Theta.Direct.localization)

theorem theorem_1_2 : LocalizedComparison Theta.Direct.forward backward :=
  comparison.localizedComparison

theorem theta_grid (n : ℕ) :
    ∃ (F : RelFun (spaces n) (Theta.Positive.Rect.Direct.models n))
      (G : RelFun (Theta.Positive.Rect.Direct.models n) (spaces n)),
      Tamsamani.DetectsWeak F ∧ Tamsamani.DetectsWeak G ∧
      Comparison F G ∧ LocalizedComparison F G := by
  obtain ⟨F,G,a,b,_,_,d⟩ := Theta.Direct.theta_grid_localizations n
  have h := compared (Strings.both d)
  exact ⟨F,G,a,b,h,h.localizedComparison⟩

open Theta.Positive (Related)
open Theta (Transform)
open Cells.Native.FourNerve (real Recursive action)

/-- The globular labels, the two universal properties and the representatives
of the same quasi-inverse, with the original action on every strict map. -/
theorem joint :
    Theta.Direct.Labelled Theta.Direct.forward ∧
    Tamsamani.DetectsWeak Theta.Direct.forward ∧ Tamsamani.DetectsWeak backward ∧
    DiagramInverses Theta.Direct.forward backward ∧ Comparison Theta.Direct.forward backward ∧
    LocalizedComparison Theta.Direct.forward backward ∧
    ∃ (p : ∀ X : (spaces 4).Obj, Transform (real (backward.obj X).val) X.val)
      (q : ∀ X : (spaces 4).Obj, Transform X.val (real (backward.obj X).val)),
      (∀ X, Recursive (backward.obj X).val ∧
        (spaces 4).weak (a := Theta.Direct.forward.obj (backward.obj X)) (b := X) (p X) ∧
        (spaces 4).weak (a := X) (b := Theta.Direct.forward.obj (backward.obj X)) (q X) ∧
        Related ((p X).thenMap (q X)) (Transform.id _) ∧
        Related ((q X).thenMap (p X)) (Transform.id _)) ∧
      ∀ {X Y} (f : (spaces 4).Hom X Y),
        Related ((action (backward.map f).property).thenMap (p Y)) ((p X).thenMap f) ∧
        Related (f.thenMap (q Y)) ((q X).thenMap (action (backward.map f).property)) :=
  ⟨Theta.Direct.labelled_forward,Theta.Direct.detects.1,Theta.Direct.detects.2,Theta.Direct.diagrams,
    comparison,theorem_1_2,Theta.Direct.representatives⟩

end
end WeakUnits.Geometry.Localization.Wreath
