module
public import Geometry.DiagramCriterionApplications
public import WeakUnits.DirectThetaLocalization
public import WeakUnits.AlgebraicComparison

@[expose] public section

/-! # Localizations from the four independently stated diagram tests

Each proof takes the functors returned by the named test. It uses the
ambient weak-arrow laws, but no further properties of these functors.
-/

namespace WeakUnits.Geometry.DiagramCriterion.Selected
open CategoryTheory Categories
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Localization.Wreath
open Cells.Algebraic (source)
open Theta.Direct (spaces Labelled)
open Theta.Positive.Rect.Direct (models)
open Tamsamani (DetectsWeak)
open Tamsamani.Recursive.Essential (tupleSets)
noncomputable section

theorem strict_theta :
    ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧ Compares F G := by
  obtain ⟨F,G,l,a,b,d,_⟩ := Theta.Direct.strict_theta
  exact ⟨F,G,l,a,b,compare d⟩

theorem theta_grid (n : ℕ) :
    ∃ (F : RelFun (spaces n) (models n)) (G : RelFun (models n) (spaces n)),
      DetectsWeak F ∧ DetectsWeak G ∧ Compares F G := by
  obtain ⟨F,G,a,b,⟨u⟩,_,⟨v⟩,⟨w⟩⟩ := Theta.Direct.theta_grid n
  have k : Zigzag (.identity _) (F.follow G) := .step u
  exact ⟨F,G,a,b,compare ⟨fun _ x => k.pre x,.join (.step v) (.rev (.step w))⟩⟩

theorem proposition_15_1 (n : ℕ) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ Compares F G := by
  obtain ⟨F,G,a,b,⟨u⟩,_,_,⟨v⟩,⟨w⟩,⟨r⟩⟩ := Tamsamani.proposition_diagrams n
  have k : Zigzag (.identity _) (F.follow G) := .step u
  have l : Zigzag (.identity _) (G.follow F) := .join (.step v) (.join (.rev (.step w)) (.step r))
  exact ⟨F,G,a,b,compare ⟨fun _ x => k.pre x,l⟩⟩

theorem corollary_15_2 :
    ∃ (F : RelFun source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) source),
      Compares F G := by
  obtain ⟨F,G,d⟩ := Cells.Algebraic.corollary_diagrams
  exact ⟨F,G,compare d⟩

end
end WeakUnits.Geometry.DiagramCriterion.Selected
