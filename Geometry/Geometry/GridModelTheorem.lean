module
public import Geometry.GridDiscreteUnit
public import Geometry.ModelLocalization
public import Geometry.GridResults

@[expose] public section

/-! # Proposition 15.1 with the raw discrete diagram and the full model category -/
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

scoped instance targetMultiplicative (n : ℕ) : (Categories.weak (Target n)).IsMultiplicative :=
  Strings.multiplicative (laws n) (ids n)

theorem comparison (n : ℕ) : Comparison (discrete n) (back n) :=
  compared (Strings.both ((discrete_inverses n).localize_both
    (tamsamani_laws n) (laws n) (tamsamani_ids n) (ids n)))

theorem proposition_15_1 (n : ℕ) :
    LocalizedComparison (discrete n) (back n) ∧ Independent (discrete n) (back n) ∧
      Categories.Pair (discrete n) (back n) :=
  ⟨(comparison n).localizedComparison,(comparison n).in_models,(comparison n).diagrams.localized.ordinary⟩

end Models
end
end WeakUnits.Geometry.Multi.Global
