module
public import Geometry.ModelRepresentation
public import Geometry.UniversalComparison

@[expose] public section

/-! # Theorem 1.2 for the localization of the entire truncated presheaf model category -/
namespace WeakUnits.Geometry.Localization.ByCylinders.Model
open CategoryTheory Opposite Categories
open HomotopicalAlgebra
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
noncomputable section
open Sites.Presented (topTheta)
local instance : ModelCategory Space := Sites.Recognition.model P
theorem marking {A B : Space} (f : A ⟶ B) :
    P.ambient.weak (a := A) (b := B) f ↔ WeakEquivalence f :=
  (Sites.Recognition.equivalences P f).symm

theorem diagrams : DiagramInverses forward backward :=
  theta_inverse.comp P.backward

theorem comparison : Comparison forward backward :=
  compared (Strings.both (diagrams.localize_both CellModel.cell_laws
    P.weak_laws CellModel.cell_ids P.ids))

/-- The target here contains all presheaves on Θ₄. Its marked arrows
are exactly the weak equivalences of the truncated model structure. -/
theorem theorem_1_2 :
    LocalizedComparison forward backward ∧ Independent forward backward ∧
      Categories.Pair forward backward :=
  ⟨comparison.localizedComparison,comparison.in_models,comparison.diagrams.localized.ordinary⟩

end
end WeakUnits.Geometry.Localization.ByCylinders.Model
