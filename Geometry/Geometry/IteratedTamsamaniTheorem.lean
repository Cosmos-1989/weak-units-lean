module
public import Geometry.IteratedGridComparison

@[expose] public section

/-! # Proposition 15.1 on the tower recursively built from the category of sets -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Tamsamani (DetectsWeak)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent
  quasi inducedQuasi)
open Joyal.Image (incl Range)
open Global (gridInclusion allComplete)

/-- The arrows before localization are completion of the discrete
multisimplicial set and the tuple-fibre component functor. The target
is the full subquasicategory cut out by the iterated top-hom condition. -/
theorem proposition_15_1 (n : ℕ) :
    let T := stages n
    Categories.functor T.realize.toFun ⋙ forgetSpaces n =
      T.inclusion ⋙ Multi.j n ⋙ Global.reflect (Global.unrestricted n) ∧
    DetectsWeak T.realize ∧ DetectsWeak T.components ∧
    LocalizedComparison T.realize T.components ∧ Independent T.realize T.components ∧
    SimplicialHo.Pair T.intoGrid T.outOfGrid ∧
    T.intoGrid ≫ incl (inducedQuasi (gridInclusion n)) =
      inducedQuasi T.realize ≫ inducedQuasi (gridInclusion n) ∧
    ∀ X : Categories.Base (allComplete n),
      Range (inducedQuasi (gridInclusion n))
        ((WeakUnits.Geometry.Localization.quasiUnit (allComplete n)).app
          (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm X)) ↔
        Theta.Positive.Rect.Direct.TopDiscrete n (Sites.read (Global.indexed X.val.obj)) := by
  intro T
  exact ⟨T.factorization,T.detects_completion,T.detects_components,
    T.comparison.localizedComparison,T.comparison.in_models,T.equivalence_on_image,
    T.commutes,Global.grid_membership n⟩

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
