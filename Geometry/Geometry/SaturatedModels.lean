module
public import Geometry.UniversalComparison
public import WeakUnits.DiagramSaturation

@[expose] public section

/-! # The four relative categories in the comparisons are saturated -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open Ordinary.Relative (Saturated)
open Cells Cells.Native

theorem saturated_presheaves {I : Theta.Cat} {P : ObjectProperty (Sites.Full I)}
    {p : Theta.Pre I → Prop} (d : Sites.Describes P p) : Saturated (Sites.models P) :=
  Saturated.of_detects (Theta.DiagramClasses.saturated p) _ (Multi.inverse_detects d.relative_iso)

theorem saturated_theta (n : ℕ) : Saturated (Sites.thetaModels n) :=
  saturated_presheaves (Sites.theta_description n)

theorem saturated_folded (n : ℕ) : Saturated (Sites.foldedModels n) :=
  saturated_presheaves (Sites.iterated_description n)

theorem saturated_strict (n : ℕ) : Saturated (Globular.source n) :=
  Saturated.of_detects (saturated_theta n) _ (Sites.detects_realize n)

theorem saturated_complete (n : ℕ) : Saturated (Multi.complete n) :=
  Saturated.of_detects (saturated_folded n) _ (Multi.detects (Multi.sites_iso n))

theorem saturated_tamsamani (n : ℕ) : Saturated (Multi.tamsamani n) :=
  Saturated.of_detects (saturated_complete n) _ (Multi.Global.detects n)

end
end WeakUnits.Geometry.Localization
