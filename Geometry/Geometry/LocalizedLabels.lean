module
public import Geometry.LocalizedClassTest
public import Geometry.PureAmbientExtension
public import WeakUnits.EnrichedPureCharts
public import WeakUnits.ComparisonPaths

@[expose] public section

/-! # The intrinsic generator test depends only on the localized arrow -/
namespace WeakUnits.Geometry.Sites.Prescribed.Universal
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (Pure ObjectPresentation restrictFull)
open Theta.Indexed Theta.Indexed.Computads
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
noncomputable section
variable {n : ℕ} {Z : Pure}
    {K : SSet.{1}} {j : original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.FreeSource
variable {P : Four.{0}}
/-- An arbitrary localization of the pure site detects the same
component of the coherent labelling space on every representative. -/
theorem label_class (m : IsLocalization (marked (PureAmbient.diagrams (PureSite.arrows 4))) j)
    (h : Inert.Injective Z) {f g : plain P ⟶ Z}
    (e : (chosenHo j).map (X := PureAmbient.obj (plain P)) (Y := PureAmbient.obj Z) f =
      (chosenHo j).map (X := PureAmbient.obj (plain P)) (Y := PureAmbient.obj Z) g) :
    (chartSpace P (extend Z)).cls (label f) = (chartSpace P (extend Z)).cls (label g) := by
  have s := PureAmbient.same_class m h (A := plain P) (f := f) (g := g) e
  let p : Z ⟶ target (extend Z) := eqToHom (recover Z).symm
  have t := congrArg ((readPositiveMap p).out (readPositive (plain P))).components s
  let c := Concrete.charts (X := nerve₄ P) (fun t => Empty.elim t) (extend Z)
  have k (u : plain P ⟶ Z) : c.app (readPositiveMap (u ≫ p)).plain = label u := by
    apply Site.NatMap.ext
    rintro (_ | x) w
    · exact Empty.elim w
    rfl
  rw [← k, ← k g]
  exact congrArg c.components t

theorem comparison_class
    (m : IsLocalization (marked (PureAmbient.diagrams (PureSite.arrows 4))) j)
    (h : Inert.Injective Z) {f g : plain P ⟶ Z}
    (e : (chosenHo j).map (X := PureAmbient.obj (plain P)) (Y := PureAmbient.obj Z) f =
      (chosenHo j).map (X := PureAmbient.obj (plain P)) (Y := PureAmbient.obj Z) g) :
    ComponentComparison (label f) ↔ ComponentComparison (label g) :=
  comparison_invariant (augmented h) (label_class m h (f := f) (g := g) e)

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
