module
public import WeakUnits.PureLabelRelations
public import WeakUnits.ChangeOnSubpresheaves

@[expose] public section

/-! # Changes of two-generators by equivalent cells in the iterated hom -/

namespace WeakUnits.Cells.Plane.Comparison
open Native Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open Pasting.Arc (atEnd Joins Realizes Rel)
open PathCode Ribbon
noncomputable section
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type} {Y : Pre (siteCat 2)}

namespace StrictInput
open Theta.Indexed Theta.Indexed.CellLevel Native.Levels
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    (a : StrictInput G R) (t : Subst G a.toStrictSide.letters)

/-- Equivalence in the iterated hom at the specified parallel one-cells. -/
def equivalentSubstitution : Prop :=
  ∀ w (g : G w), a.target.rel2 (a.wire.next.map w) (a.assign w g)
    (a.toStrictSide.meaning w (t.image w g))

theorem old_value (w) (x : G w) :
    a.scene.val ((letters₂ G).letter ⟨w,x⟩) trivial =
      AtThree.plane a.toStrictSide.label₃ (a.assign w x) :=
  (a.agrees _).trans ((a.toStrictSide.images.congr trivial trivial
    (show a.rename.nerve.app ((letters₂ G).letter ⟨w,x⟩) =
       (letters₂ a.toStrictSide.letters).letter ⟨w,a.assign w x⟩ from read_inj rfl)).trans
    (a.toStrictSide.letter_value w (a.assign w x)))

theorem new_value (w) (x : G w) :
    (a.newScene t).val ((letters₂ G).letter ⟨w,x⟩) trivial =
      AtThree.plane a.toStrictSide.label₃ (a.toStrictSide.meaning w (t.image w x)) :=
  (a.toStrictSide.images.congr trivial trivial
    (disk_read (t.nerve.app ((letters₂ G).letter ⟨w,x⟩))).symm).trans
    (a.toStrictSide.disk_value w (t.image w x))

theorem moves_at (r : Recognizes a.label) (w) (x : G w) :
    a.target.rel2 (a.wire.next.map w) (a.assign w x)
        (a.toStrictSide.meaning w (t.image w x)) ↔
      Rel (evaluate (Presents.lower₂ R) boundary)
        (a.scene.val ((letters₂ G).letter ⟨w,x⟩) trivial)
        ((a.newScene t).val ((letters₂ G).letter ⟨w,x⟩) trivial) := by
  rw [a.old_value,a.new_value]
  apply (r.two _ _ _).trans
  let y := a.toStrictSide.meaning w (t.image w x)
  change Rel (boundaryMap (Presents.lower₂ R))
    ((lab₂ a.label).app (cell₂ a.target ⟨_,a.assign w x⟩))
    ((lab₂ a.label).app (cell₂ a.target ⟨_,y⟩)) ↔ _
  erw [label₂ (v := a.label) (a.assign w x),label₂ (v := a.label) y]

theorem moves_iff (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (c : ComponentComparison a.label) : a.moves t ↔ a.equivalentSubstitution t :=
  ⟨fun h w x => (a.moves_at t (c.recognizes u k z) w x).mpr (h ⟨w,x⟩),
    fun h i => (a.moves_at t (c.recognizes u k z) i.1 i.2).mp (h i.1 i.2)⟩

end StrictInput

end
end WeakUnits.Cells.Plane.Comparison
