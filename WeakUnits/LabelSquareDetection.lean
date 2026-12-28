module
public import WeakUnits.TowerLabelSquare
public import WeakUnits.CellMorphisms
public import WeakUnits.RecognizedEquivalences

@[expose] public section

/-! # Recognition detects the relative structure on strict labelled substitutions -/

namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Tower.Coord (name head)
open Labels.Joint (individual)
open Outer.DK (onHomAt sends)
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w} {f : FaceMap S T}
namespace LabelSquare
open Rectangular (restrictLabel square_iff)
variable {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : C → Pre (theta n)} {q : Family U Y} {r : Family V Z}
    (g : LabelSquare p q r) (k : ∀ a, Outer.CompleteSegal (Y a))
    (l : ∀ a, Outer.CompleteSegal (Z a))
    (t : ∀ a, Rect.Multi.Top (Y a)) (u : ∀ a, Rect.Multi.Top (Z a))
    (a : Covers U q) (b : Covers V r)

include l in
theorem rectangular : Rectangular.Square p g.app (restrictLabel q) (restrictLabel r) := by
  refine (square_iff (q := q) (p := r) l (fun _ => rfl) (fun _ => rfl)).mpr ?_
  intro i
  rw [g.commutes]
  rfl

include g k l t u a b

theorem preserves_cells : p.preservesCells :=
  (Tower.Strict.marked_cells (recognize k t a).recursive (recognize l u b).recursive p).mp
    (Recognition.marked p g.app g.commutes (recognize k t a) (recognize l u b))

theorem detects : p.cellDK ↔ ∀ i, Realization.Pointwise (g.app i) :=
  (Tower.Strict.dk_cells (recognize l u b).recursive p).symm.trans
    ((g.rectangular l).dk_iff l k t u ((Rectangular.strict k q).mpr a)
      ((Rectangular.strict l r).mpr b))

end LabelSquare
end
end WeakUnits.Cells.Native.Recognition
