module
public import WeakUnits.EnrichedSelection
public import WeakUnits.EnrichmentCategory

@[expose] public section

/-! # All four projection computations for the two strict selector products -/
namespace WeakUnits.Cells.Native.Enrichment.Selection
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open J (walking)
open Pasting (HEquiv)
open Pasting.Translation (Test IsPoint product_test test_iff)
open Globular.Products (onArrows projections)
variable {X Y : Model n} {t : (theta n).Obj}
variable (f : Arrow (walking n) X) (Y : Model n)
abbrev bindLeft := onArrows f (Globular.Arrow.id Y)
abbrev bindRight := onArrows (Globular.Arrow.id Y) f

theorem left_fixed :
    (bindLeft f Y).send.thenMap (first X Y).send =
      (first (walking n) Y).send.thenMap f.send := by
  rw [← Globular.Arrow.compose,← Globular.Arrow.compose]
  exact congrArg Globular.Arrow.send (Globular.Products.projections _ _).1

theorem left_free :
    (bindLeft f Y).send.thenMap (second X Y).send =
      (second (walking n) Y).send := by
  rw [← Globular.Arrow.compose]
  exact congrArg Globular.Arrow.send ((Globular.Products.projections _ _).2.trans (right_id _))

theorem right_fixed :
    (bindRight f Y).send.thenMap (second Y X).send =
      (second Y (walking n)).send.thenMap f.send := by
  rw [← Globular.Arrow.compose,← Globular.Arrow.compose]
  exact congrArg Globular.Arrow.send (Globular.Products.projections _ _).2

theorem right_free :
    (bindRight f Y).send.thenMap (first Y X).send =
      (first Y (walking n)).send := by
  rw [← Globular.Arrow.compose]
  exact congrArg Globular.Arrow.send ((Globular.Products.projections _ _).1.trans (right_id _))

end
end WeakUnits.Cells.Native.Enrichment.Selection
