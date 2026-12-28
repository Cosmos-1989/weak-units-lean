module
public import Geometry.UniversalComparison
public import Geometry.StandardComparisons
public import WeakUnits.CellSourceComparison
public import WeakUnits.CellLocalizations

@[expose] public section

/-! # Universal localizations from the recursive cell tests in up to four directions -/

namespace WeakUnits.Geometry.Localization.Intrinsic
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native.CellModel
open scoped WeakUnits.Geometry.Strings

scoped instance (n : ℕ) [Cells.Native.J.UpToFour n] : (weak (source n)).IsMultiplicative :=
  Strings.multiplicative cell_laws cell_ids

local instance (n : ℕ) : (weak (Cells.Native.Globular.source n)).IsMultiplicative :=
  Strings.multiplicative (recursive_laws n) (Cells.Native.Globular.identities n)

/-- Complete Θ with 0-truncated top homs. -/
theorem theta : Comparison Cells.Native.CellModel.realization fromTheta :=
  compared (Strings.both theta_inverses)

theorem theorem_1_2 : LocalizedComparison Cells.Native.CellModel.realization fromTheta :=
  theta.localizedComparison

theorem fourfold : Comparison Cells.Native.CellModel.folded fromFolded :=
  compared (Strings.both folded_inverses)

theorem folded_localization : LocalizedComparison Cells.Native.CellModel.folded fromFolded :=
  fourfold.localizedComparison

theorem tamsamani : Comparison toSets fromSets :=
  compared (Strings.both sets_inverses)

theorem corollary_15_2 : LocalizedComparison toSets fromSets :=
  tamsamani.localizedComparison

/-- The identity on cells gives the comparison with the recursive realization source. -/
theorem change (n : ℕ) [Cells.Native.J.UpToFour n] :
    Comparison (toGlobular (n := n)) ofGlobular :=
  compared (Strings.both change_localized)

theorem change_universal (n : ℕ) [Cells.Native.J.UpToFour n] :
    LocalizedComparison (toGlobular (n := n)) ofGlobular :=
  (change n).localizedComparison

theorem source_change : Comparison (toGlobular (n := 4)) ofGlobular := change 4

end
end WeakUnits.Geometry.Localization.Intrinsic
