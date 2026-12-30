module
public import Geometry.ContravariantMappingSpaces
public import Geometry.ExactImageArrows

@[expose] public section

/-! # The simplicial weak equivalences detected in any localization of spaces -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open scoped Simplicial
open Joyal.Marked (IsLocalization)
open Joyal.Nerves (mark bundle data)
open Pasting.Ho (cls invertible)
noncomputable section
variable {K L : SSet.{0}} {T : SSet.{1}} {l : nerve SSet.{0} ⟶ T}
def homotopyTest : Ordinary.Fun (data Small.weak).toCategory Pasting.Ho.category where
  obj X := fromSet (Right.model.obj X)
  map f := cls (extract (Right.model.map f))
  one X := congrArg (fun t => cls (extract t)) (Right.model.map_id X)
  mul f g := congrArg (fun t => cls (extract t)) (Right.model.map_comp f g)

theorem test_iff (f : K ⟶ L) : Small.weak f ↔
    Ordinary.UnitArrow (A := Pasting.Ho.category) (homotopyTest.map (a := K) (b := L) f) := by
  rw [Small.weak_by_replacement,Small.equivalence]
  exact (Pasting.Ho.invertible (extract (Right.model.map f))).symm

theorem saturated_spaces : Ordinary.Relative.Saturated (data Small.weak) := by
  intro X Y f h
  have k : Ordinary.Relative.Inverts (C := data Small.weak) homotopyTest :=
    Pasting.Ho.inverts _ (fun {_ _} g a => (test_iff g).mp a)
  exact (test_iff f).mpr (h.test homotopyTest k)

theorem space_edge (d : IsLocalization (mark Small.weak) l) (f : K ⟶ L) :
    Small.weak f ↔
      Joyal.IsoEdge (X := T) (l.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let i := (bundle Small.weak).inv ≫ l
  have e : IsLocalization (WeakUnits.Geometry.Localization.marked (data Small.weak)) i :=
    Joyal.Reversal.pre_iso d (bundle Small.weak).symm
  have h := WeakUnits.Geometry.Localization.exact_marks saturated_spaces
  let X : Categories.Base (data Small.weak) := ⟨K⟩
  let Y : Categories.Base (data Small.weak) := ⟨L⟩
  let g : X ⟶ Y := f
  have k := h.edge e g
  exact k.trans (iff_of_eq (congrArg (Joyal.IsoEdge (X := T))
    (congrArg (l.app (op ⦋1⦌)) (CategoryTheory.nerveMap_app_mk₁
      (Joyal.Nerves.unpack Small.weak) g))))

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
