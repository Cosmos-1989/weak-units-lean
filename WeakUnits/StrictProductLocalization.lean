module
public import WeakUnits.StrictProductMapping
public import WeakUnits.GlobularInverses

@[expose] public section

/-! # Products in dimension four after infinity-categorical localization -/
namespace WeakUnits.Cells.Native.Globular.Products
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Tower Tower.Tensor
noncomputable section
variable {n : Nat} {X Y Z W : Model n}
open Rezk.Kan (Invertible)
open Rezk.Kan.Enriched.ViaModels (testCone)
open Pasting (HEquiv SimpIso)
open Pasting.Coordinates (joint)

open Rezk.Kan (MG.Ids)
open Rezk.Kan.Enriched (via)
open Rect.Multi (truncated)

theorem localized (T X Y : Model 4)
    (p : Rezk.Kan.MG.Presents (via (truncated 4).contains)) :
    Invertible (testCone (A := source 4) (Y := binary X Y) (I := Bool)
      (identities 4) (R := factors X Y) (π X Y) T) :=
  (Rezk.Kan.Enriched.ViaModels.product_test
    (M := (truncated 4).contains) (A := source 4) (F := Globular.realization 4)
    (h := identities 4) (Y := binary X Y) (R := factors X Y)
    (Theory.truncated 4) (Rezk.Kan.MG.globular_ids 4) p
    theta_inverses.infinity (π X Y) T).mpr (cone_equiv T X Y)

end
end WeakUnits.Cells.Native.Globular.Products
