module
public import Geometry.UniversalComparison
public import Geometry.StandardComparisons
public import WeakUnits.CellLocalizations

@[expose] public section

/-! # Universal localizations from the recursive cell tests in four directions -/

namespace WeakUnits.Geometry.Localization.Intrinsic
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native.CellModel
open scoped WeakUnits.Geometry.Strings

scoped instance : (weak (source 4)).IsMultiplicative :=
  Strings.multiplicative laws Cells.Native.CellModel.identities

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
theorem source_change : Comparison toGlobular ofGlobular := by
  have d : DiagramInverses toGlobular ofGlobular := by
    unfold DiagramInverses
    rw [to_of,of_to]
    exact ⟨fun _ _ => .refl _,.refl _⟩
  exact compared (Strings.both (d.localize_both laws Cells.Native.Globular.source_laws
    Cells.Native.CellModel.identities (Cells.Native.Globular.identities _)))

end
end WeakUnits.Geometry.Localization.Intrinsic
