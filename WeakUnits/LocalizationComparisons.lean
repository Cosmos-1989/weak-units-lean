module
public import WeakUnits.LocalizationIdentities

@[expose] public section

/-! # The strict, folded and Tamsamani comparison theorems by the localization property -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B} {F : RelFun C D}
open Rewriting.Construction.Tower.Replacement
open Theta.Positive.Rect.Multi (four realizeFour truncated)
open Tamsamani.Coordinates.Completion (toTam realize toTheta)
open Tamsamani.Coordinates (discretize)
open Tamsamani.Recursive.Essential (sets)

/-- Theorem 1.2 for the marked strict realization into the Θ model. -/
theorem strict_theta : Equivalence realizationFunctor :=
  (standard _ source_ids theta_ids).mp CSS.realization

/-- Theorem 1.2 for the realization landing in complete four-fold spaces. -/
theorem strict_four : Equivalence realizeFour :=
  (standard _ source_ids (folded_ids 4)).mp CSS.four

/-- Proposition 15.1. The direct and reverse functors both induce
    homotopy equivalences of the full spaces of inverting functors. -/
theorem tamsamani (n) : Equivalence (realize n) :=
  (standard _ (tam_ids n) (folded_ids n)).mp (CSS.tamsamani n)

theorem discretization (n) : Equivalence (discretize n) :=
  (standard _ (folded_ids n) (tam_ids n)).mp (CSS.discrete n)

theorem tam_theta (n) : Equivalence (toTheta n) :=
  (standard _ (tam_ids n) (globular_ids n)).mp (CSS.theta n)

/-- Corollary 15.2 for every complete target. -/
theorem corollary : Equivalence toTam := strict_four.comp (discretization 4)

/-- Independence of the chosen complete Segal presentations in dimension four. -/
theorem four_models {i : Hom (ordinary withHoms) A} {j : Hom (ordinary four) B}
    (a : Presents i) (b : Presents j) :
    ∃ g : Hom A B, Homotopic (i.comp g) ((onOrdinary realizeFour).comp j) ∧ Invertible g :=
  strict_four.induced a b

theorem tam_models (n) {i : Hom (ordinary (sets.{0} n)) A}
    {j : Hom (ordinary (truncated n).target) B} (a : Presents i) (b : Presents j) :
    ∃ g : Hom A B, Homotopic (i.comp g) ((onOrdinary (realize n)).comp j) ∧ Invertible g :=
  Equivalence.induced (F := realize n) (tamsamani n) a b

theorem corollary_models {i : Hom (ordinary withHoms) A} {j : Hom (ordinary (sets.{0} 4)) B}
    (a : Presents i) (b : Presents j) :
    ∃ g : Hom A B, Homotopic (i.comp g) ((onOrdinary toTam).comp j) ∧ Invertible g :=
  corollary.induced a b

end MG

end
end WeakUnits.Rezk.Kan
