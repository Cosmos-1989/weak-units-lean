module
public import WeakUnits.CellSourceIso
public import WeakUnits.GlobularPresentations
public import WeakUnits.TransportDiagramInverses

@[expose] public section

/-! # Comparing the two relative sources with exactly n available directions -/

namespace WeakUnits.Cells.Native.CellModel
open Theta Theta.Site Theta.Positive
open Ordinary (RelFun DiagramInverses LocalizedInverses)
open Rezk.Kan
open Rect.Multi (truncated)
noncomputable section
variable {n : Nat}

/-- Pointwise two-out-of-three gives the laws for the recursive strict
source in every finite dimension, without a section functor. -/
theorem recursive_laws (n : Nat) : Rezk.WeakLaws (Globular.source n) where
  compose {a b c f g} u v := by
    apply (Globular.reflects _).mp
    rw [(Globular.realization n).mul]
    exact fun t => ((Globular.realization n).weak f u t).comp
      ((Globular.realization n).weak g v t)
  cancel {a b c f g} v w := by
    have e := (Globular.realization n).weak _ w
    rw [(Globular.realization n).mul] at e
    exact (Globular.reflects _).mp fun t =>
      Pasting.HEquiv.cancel_right ((Globular.realization n).weak g v t) (e t)

variable [J.UpToFour n]

theorem cell_laws : Rezk.WeakLaws (source n) := (iso (n := n)).laws (recursive_laws n)

theorem cell_ids : MG.Ids (source n) := fun X =>
  (ofGlobular (n := n)).weak _ (Globular.identities n (toModel X))

theorem change_diagrams :
    DiagramInverses (toGlobular (n := n)) (ofGlobular (n := n)) := by
  unfold DiagramInverses
  rw [to_of,of_to]
  exact ⟨fun _ _ => .refl _,.refl _⟩

theorem change_localized : LocalizedInverses (toGlobular (n := n)) ofGlobular :=
  change_diagrams.localize_both cell_laws (recursive_laws n) cell_ids (Globular.identities n)

theorem cells_realize (X Y : Model n) (p : Arrow X Y) :
    (truncated n).source.weak ((Globular.realization n).map (toArrow p)) ↔
      (source n).weak (a := X) (b := Y) p :=
  (Globular.reflects _).trans (Tower.Strict.dk_cells (recursive Y) p.read)

end
end WeakUnits.Cells.Native.CellModel
