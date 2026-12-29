module
public import WeakUnits.NormalizedCylinderLifts

@[expose] public section

/-! # Every normalized system of cylinder lifts supplies the required transformations -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {n : Nat} {A B D : Model n}
namespace Realized
open MG.Edges (Assignment)
variable (P : Chosen n)

abbrev Assigned (P : Chosen n) := Assignment (source n) (truncated n).source (target P)
variable {P} (M : Assigned P)

abbrev entry (f : Arrow A B) : Transform (P A).obj (P B).obj :=
  M.map (a := A) (b := B) f

def ByLabels := ∀ {A B : Model n} (f : Arrow A B),
  (Display.labels A (P B)).cls ((P A).selected (P B) (entry M f)) =
    (Display.labels A (P B)).cls ((P B).specified f)

def computed (q : Choices P) (u : Normal P q) : Assigned P where
  map {A B} f := (P A).evaluate (P B) (f := f) (q f)
  unit A := by
    change (P A).evaluate (P A) (f := Arrow.id A) (q (Arrow.id A)) = Transform.id _
    exact (congrArg ((P A).evaluate (P A) (f := Arrow.id A)) (u A)).trans
      (evaluates_to_id P A)

theorem by_labels (q : Choices P) (u : Normal P q) : ByLabels (computed (P := P) q u) :=
  fun {A B} f => ((P A).represents_iff (P B) f _).mp ((P A).represents (P B) (f := f) (q f))

theorem ByLabels.detect (h : ByLabels M) (f : Arrow A B) :
    Pointwise (entry M f) ↔ f.read.DK :=
  (P A).detects (P B) (((P A).represents_iff (P B) f _).mpr (h f))

theorem ByLabels.compose (h : ByLabels M) (f : Arrow A B) (g : Arrow B D) :
    Related (entry M (f.seq g)) ((entry M f).thenMap (entry M g)) :=
  (P A).unique (P D) (((P A).represents_iff (P D) _ _).mpr (h (f.seq g)))
    ((P A).compose (P B) (P D) (((P A).represents_iff (P B) _ _).mpr (h f))
      (((P B).represents_iff (P D) _ _).mpr (h g)))

def preferred (P : Chosen n) : Assigned P := computed (chosen P) (chosen_one P)

theorem preferred_labels (P : Chosen n) : ByLabels (preferred P) :=
  by_labels (chosen P) (chosen_one P)

theorem on_nonidentities (P : Chosen n) (f : Arrow A B) (h : ¬ (A = B ∧ HEq f (Arrow.id A))) :
    entry (preferred P) f = (P A).action (P B) f :=
  congrArg ((P A).evaluate (P B) (f := f))
    (unchanged P (fun {A B} f => (P A).choose (P B) f) f h)

end Realized
end
end WeakUnits.Cells.Native.Globular
