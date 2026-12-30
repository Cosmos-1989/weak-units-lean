module
public import WeakUnits.TableContraction
public import WeakUnits.StrictPresentationChange
public import WeakUnits.ActualRootCriteria

@[expose] public section

/-! # The interval tables in the original free tower -/
namespace WeakUnits.Theta.Indexed.Computads.Adjoin
open Site Positive Positive.PureSite
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource
open CellLevel Bundle Assignment Canonical
open Cells.Native.Diagram
open Positive.PureSite.Term (Cell Presentation presentations change inverseChange)
open Plane.Band Plane.Panel Plane.Tiling
noncomputable section
variable {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)

abbrev planeNerve := (planeIso X Y).nerve at₂.hi

abbrev planeWord (p : Cell (at₂.hi.nerve Y.out)) : Alphabet.Word (two (G X Y)) :=
  (planeNerve X Y).inv.app p

abbrev tile (p : Cell (at₂.hi.nerve Y.out)) := readDisk (planeWord X Y p)

variable (p : Cell (at₂.hi.nerve Y.out))

theorem tile_generator :
    Y.generator p ↔ ∃ g : G X Y (tile X Y p).wall, includeGen _ g = (tile X Y p).val := by
  have e : (letters₂ (G X Y)).generated (planeWord X Y p) ↔ Y.generator p := by
    have h := match_faces X Y (planeWord X Y p)
    exact h.trans (iff_of_eq (congrArg Y.generator ((planeNerve X Y).right p)))
  exact e.symm.trans (Panel.area_generated.trans (Arity.one _))

def tableRead :
    Ordinary.Fun (presentations p) (tableCategory (tile X Y p)) :=
  Bar.seq (change (planeNerve X Y).inv p) (toTables (planeWord X Y p))

def tableWrite :
    Ordinary.Fun (tableCategory (tile X Y p)) (presentations p) :=
  Bar.seq (fromTables (PathCode.widths X.E) (planeWord X Y p))
    (inverseChange (planeNerve X Y).symm p)

theorem restore :
    Bar.seq (tableRead X Y p) (tableWrite X Y p) = Bar.ident (presentations p) := by
  change Bar.seq (Bar.seq (change (planeNerve X Y).inv p)
    (Bar.seq (toTables (planeWord X Y p))
      (fromTables (PathCode.widths X.E) (planeWord X Y p))))
    (inverseChange (planeNerve X Y).symm p) = _
  erw [to_from (PathCode.widths X.E) (planeWord X Y p)]
  exact Term.strict_unchange (planeNerve X Y).symm p

theorem recover :
    Bar.seq (tableWrite X Y p) (tableRead X Y p) = Bar.ident (tableCategory (tile X Y p)) := by
  change Bar.seq (Bar.seq (fromTables (PathCode.widths X.E) (planeWord X Y p))
    (Bar.seq (inverseChange (planeNerve X Y).symm p)
      (change (planeNerve X Y).symm.to p))) (toTables (planeWord X Y p)) = _
  erw [Term.strict_rechange (planeNerve X Y).symm p]
  exact from_to (PathCode.widths X.E) (planeWord X Y p)

end
end WeakUnits.Theta.Indexed.Computads.Adjoin
