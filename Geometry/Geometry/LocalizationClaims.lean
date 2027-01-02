module
public import Geometry.RecursiveSection
public import Geometry.ConcreteLocalizations
public import Geometry.IteratedTamsamaniTheorem

@[expose] public section

/-! # Localization statements for the actual recursive categories

The forward functors are fixed before the equivalences are asserted. In particular
the source in dimension four has no extra choice of labels or units.
-/
namespace WeakUnits.Paper
open CategoryTheory Opposite
open Geometry Geometry.Categories Geometry.Localization
open scoped Simplicial WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open scoped WeakUnits.Geometry.Localization.Wreath WeakUnits.Geometry.Localization.RecursiveSource
open scoped WeakUnits.Geometry.Multi WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Ordinary (RelFun Change)
open Geometry.Localization.RecursiveSource (ambient send toTheta fromTheta toSets ofSets)
open Geometry.Localization.RecursiveSource.Positive (markedNerve realizedNerve)
open Geometry.Multi.Iteration.Iterated (stages)
open Geometry.Sites.Presented (thetaInclusion allTheta weakTheta)
open Geometry.Multi.Global (gridInclusion allComplete weakGrid)
open Geometry.Joyal.Marked (IsLocalization)
open Geometry.DiagramCriterion (Presents onNerve TwoSided)
open Cells.DefinitionSeven (source)
noncomputable section

/-- The original nerve square, both inverse laws and the intrinsic full target
for every localization of the ambient category of complete Θ₄-spaces. -/
def item_1_2 : Prop :=
  markedNerve ⋙ Sites.MarkedCompletion.prescribedFunctor 4 = realizedNerve ∧
  quasiUnit source ≫ toTheta ≫ Joyal.Image.incl (inducedQuasi (thetaInclusion 4)) =
    originalMap ambient ≫ quasiUnit (allTheta 4) ∧
  IsLocalization (marked source) (quasiUnit source) ∧
  IsLocalization (marked (allTheta 4)) (quasiUnit (allTheta 4)) ∧
  (quasi source).Quasicategory ∧ (weakTheta 4).Quasicategory ∧
  TwoSided toTheta fromTheta ∧
  ∀ {Y : SSet.{1}} {j : original (allTheta 4) ⟶ Y}, IsLocalization (marked (allTheta 4)) j →
    (∃! f : original source ⟶ targetOf j (thetaCondition 4),
      IsLocalization (marked source) f ∧
        f ≫ forgetProperty j (thetaCondition 4) = originalMap ambient ≫ j) ∧
    ∀ X : Base (allTheta 4), RepresentsProperty j (thetaCondition 4)
      (j.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm X)) ↔ Sites.Truncated X.val.obj

/-- A single relative section with a natural span of weak equivalences on
the entire relative category of fibrant, top-truncated Θ₄-spaces. -/
def item_13_1 : Prop :=
  ∃ (Q : RelFun (Sites.thetaModels 4) source)
    (H : RelFun (Sites.thetaModels 4) (Sites.thetaModels 4))
    (p : Change H (Q.follow send)) (q : Change H (.identity _)),
    Wreath.Resolution.Family p ∧ Wreath.Resolution.Family q

/-- The recursive tower starts at sets. Membership in the full target is
tested on the ambient completion, including in dimension zero. -/
def item_15_1 : Prop :=
  ∀ n : ℕ, let T := stages n
    Categories.functor T.realize.toFun ⋙ Multi.forgetSpaces n =
      T.inclusion ⋙ Multi.j n ⋙ Multi.Global.reflect (Multi.Global.unrestricted n) ∧
    Tamsamani.DetectsWeak T.realize ∧ Tamsamani.DetectsWeak T.components ∧
    IsLocalization (marked T.relative) (quasiUnit T.relative) ∧
    IsLocalization (marked (allComplete n)) (quasiUnit (allComplete n)) ∧
    (quasi T.relative).Quasicategory ∧ (weakGrid n).Quasicategory ∧
    TwoSided T.intoGrid T.outOfGrid ∧
    T.intoGrid ≫ Joyal.Image.incl (inducedQuasi (gridInclusion n)) =
      inducedQuasi T.realize ≫ inducedQuasi (gridInclusion n) ∧
    ∀ X : Base (allComplete n), Joyal.Image.Range (inducedQuasi (gridInclusion n))
      ((quasiUnit (allComplete n)).app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm X)) ↔
      Theta.Positive.Rect.Direct.TopDiscrete n (Sites.read (Multi.Global.indexed X.val.obj))

/-- The same relative functors induce the equivalence of quasicategories
and the equivalence of Mathlib ordinary localizations, with both squares. -/
def item_15_2 : Prop :=
  let T := stages 4
  let F := toSets T
  let G := ofSets T
  F = (send.follow (Multi.fromTheta 4)).follow T.components ∧
  (∃ (K L : SSet.{1}) (i : original source ⟶ K) (j : original T.relative ⟶ L)
      (p : K ⟶ L) (q : L ⟶ K),
    Presents source i ∧ Presents T.relative j ∧
      i ≫ p = onNerve F ≫ j ∧ j ≫ q = onNerve G ≫ i ∧ TwoSided p q) ∧
  ∃ e : (weak source).Localization ≌ (weak T.relative).Localization,
    Nonempty (Categories.functor F.toFun ⋙ (weak T.relative).Q ≅ (weak source).Q ⋙ e.functor) ∧
    Nonempty (Categories.functor G.toFun ⋙ (weak source).Q ≅ (weak T.relative).Q ⋙ e.inverse)

end
end WeakUnits.Paper
