module
public import Geometry.LocalizedMappingSpaces
public import Geometry.AmbientComparison
public import Geometry.GlobalComparison

@[expose] public section

/-! # Local comparisons on the presheaf and multisimplicial categories -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
noncomputable section
open WeakUnits.Geometry.Localization (LocalComparison)
namespace Sites

theorem theorem_1_2_mapping :
    LocalComparison (realize 4) ∧ LocalComparison choose := theorem_1_2.homs

theorem intrinsic_mapping :
    LocalComparison intrinsic ∧ LocalComparison chooseIntrinsic := intrinsic_comparison.homs

theorem fold_mapping (n : ℕ) :
    LocalComparison (fold n) ∧ LocalComparison (unfoldModel n) := (fold_comparison n).homs

namespace Reflection

theorem ambient_mapping (n : ℕ) :
    LocalComparison (toModels n) ∧ LocalComparison (forget n) := (comparison n).homs

theorem globular_mapping :
    LocalComparison ((Sites.realize 4).follow (forget 4)) ∧
    LocalComparison ((toModels 4).follow choose) := globular.homs

end Reflection
end Sites

namespace Multi.Global
open scoped Sites.Presented

theorem proposition_15_1_mapping (n : ℕ) :
    LocalComparison (forward n) ∧ LocalComparison (D n) := (proposition_15_1 n).homs

theorem corollary_15_2_mapping :
    LocalComparison ((realize 4).follow (D 4)) ∧
    LocalComparison ((forward 4).follow choose) := corollary_15_2.homs

theorem via_truncation_mapping (n : ℕ) :
    LocalComparison ((completedInput n).follow (truncatedGrid n).forget) ∧
    LocalComparison (((truncatedGrid n).toModels.follow (sites_iso n).inverse).follow (D n)) :=
  (via_truncation n).homs

end Multi.Global
end
end WeakUnits.Geometry
