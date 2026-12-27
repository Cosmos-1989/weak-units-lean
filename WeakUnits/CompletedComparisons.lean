module
public import WeakUnits.CompletedNerves
public import WeakUnits.NerveVerticalEquivalence
public import WeakUnits.TamNerveEquivalence

@[expose] public section

/-! # Theorem 1.2, Proposition 15.1 and Corollary 15.2 on completed classifying diagrams -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace CSS
open Ordinary (RelFun Relative)
variable {C C' D D' : Relative.{1,0}} {F : RelFun C D}
open Rewriting.Construction.Tower.Replacement
open Theta.Positive.Rect.Multi (realizeFour)
open Tamsamani.Coordinates.Completion (toTam)
open Tamsamani.Coordinates (discretize)
open Tamsamani.Coordinates.Completion (realize toTheta nerve_equivalence
  theta_nerve_equivalence inverse_nerve_equivalence)

/-- The comparison of Section 13 after complete Segal reflection. -/
theorem realization : Invertible (induced realizationFunctor) :=
  of_resolved realization_resolved.joint

theorem four : Invertible (induced realizeFour) :=
  of_resolved four_resolved.joint

/-- The recursive comparison of Proposition 15.1 in every dimension. -/
theorem tamsamani (n) : Invertible (induced (realize n)) :=
  relative (nerve_equivalence n)

theorem discrete (n) : Invertible (induced (discretize n)) :=
  relative (inverse_nerve_equivalence n)

theorem theta (n) : Invertible (induced (toTheta n)) :=
  relative (theta_nerve_equivalence n)

/-- The direct functor of Corollary 15.2 from recursive strict sources
    to the four-fold simplicial sets with their recursive equivalences. -/
theorem corollary : Invertible (induced toTam) :=
  of_resolved tam_resolved.joint

/-- The uncompleted diagrams already pass the full mapping-space tests
    into every vertically fibrant target. -/
theorem all_fibrant {Z : Space.{1} 1} (k : Fibrant Z) :
    Invertible (restrict (nerveMap realizationFunctor) Z) ∧
    Invertible (restrict (nerveMap realizeFour) Z) ∧
    Invertible (restrict (nerveMap toTam) Z) :=
  ⟨invertible_restrict realization_resolved.joint k,
    invertible_restrict four_resolved.joint k,invertible_restrict tam_resolved.joint k⟩

end CSS

end
end WeakUnits.Rezk.Kan
