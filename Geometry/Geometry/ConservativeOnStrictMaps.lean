module
public import Geometry.TestingAllArrows
public import Geometry.ReversedEquivalences

@[expose] public section

/-! # A conservativity criterion on every edge of the localized source -/
namespace WeakUnits.Geometry.Localization.StrictTest
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Joyal.Marked (IsLocalization)
open Joyal (IsoEdge)
variable {C D : Relative.{1,0}} {X Y Z : SSet.{1}}
open SSet (mapHomotopyCategory mapHomotopyCategory_map_homMk)
open CategoryTheory.ComposableArrows (mk₁)
variable [(weak C).IsMultiplicative] {i : original C ⟶ X}
def Conservative (g : X ⟶ Y) : Prop :=
  ∀ e, IsoEdge (X := Y) (g.app _ e) → IsoEdge (X := X) e

theorem of_test (a : IsLocalization (marked C) i)
    (R : RelFun D C) (h : Ordinary.Equivalence R.induced) (v : (includeWords D).Full)
    (g : X ⟶ Y) (k : ∀ ⦃x y : Base C⦄ (f : x ⟶ y),
      IsoEdge (X := Y) ((i ≫ g).app (op ⦋1⦌) (mk₁ f)) → weak C f) : Conservative g := by
  let U := (localizer R).functor ⋙ chosenHo i
  obtain ⟨l,r⟩ := transport a R h v
  have d : ∀ ⦃x y : Base D⦄ (f : x ⟶ y),
      IsIso ((mapHomotopyCategory g).map (U.map f)) → IsIso (U.map f) := by
    intro x y f t
    let u := (localizer R).functor.map f
    change IsIso ((mapHomotopyCategory g).map (SSet.HomotopyCategory.homMk
      ((CategoryTheory.nerve.edgeMk u).map i))) at t
    rw [mapHomotopyCategory_map_homMk] at t
    exact chosenHo_inverts a u (k u ((Joyal.isIso_iff _).mp t))
  intro e w
  apply detect U (mapHomotopyCategory g) d (SSet.HomotopyCategory.homMk
    (Joyal.edgeOf (X := X) e))
  rw [mapHomotopyCategory_map_homMk]
  exact (Joyal.isIso_iff _).mpr w

theorem opposite_criterion [X.Quasicategory] [Y.Quasicategory] (g : X.op ⟶ Y)
    (d : Conservative (Joyal.Reversal.turn g)) : Conservative g := by
  intro e w
  have k := d (SSet.opObjEquiv e) (Joyal.Reversal.reverse_edge w)
  exact Joyal.Reversal.reverse_edge k

theorem Conservative.iff {g : X ⟶ Y} (d : Conservative g) (e : X _⦋1⦌) :
    IsoEdge (X := Y) (g.app _ e) ↔ IsoEdge (X := X) e :=
  ⟨d e,fun t => t.map g⟩

end
end WeakUnits.Geometry.Localization.StrictTest
