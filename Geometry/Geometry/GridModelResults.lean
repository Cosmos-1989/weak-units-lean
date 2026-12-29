module
public import Geometry.DiscreteReplacements
public import Geometry.GridModelCorollary
public import Geometry.FullGridTarget

@[expose] public section

/-! # The model in Proposition 15.1 and its full subcategory -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open ObjectProperty (homMk)
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
open Sites.Presented (topTheta)

/-- The same completion is available before and after imposing top
truncation. The essential image is taken in the larger localization. -/
theorem proposition_15_1_full_model (n : ℕ) :
    (∀ X : (tamsamani n).Obj,
      TrivialUnit (unrestricted n) (input X) ∧ TrivialUnit (truncatedGrid n) (input X)) ∧
    LocalizedComparison (discrete n) (back n) ∧
    SimplicialHo.Pair (intoGrid n) (outOfGrid n) :=
  ⟨two_replacements, (proposition_15_1 n).1, proposition_15_1_full n⟩

end Models
end
end WeakUnits.Geometry.Multi.Global
