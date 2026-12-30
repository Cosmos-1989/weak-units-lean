module
public import WeakUnits.PositiveStrictFunctors
public import WeakUnits.FiniteTowerCategory

@[expose] public section

/-! # Full faithfulness for recursively marked systems and strict unit-preserving functors -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Positive Cells.Native.Union Tower
noncomputable section
variable {n : Nat} {X Y : Globular.Model n}
abbrev weakUnits (X : Globular.Model n) := X.val.marks PUnit.unit

def marked (p : Globular.Arrow X Y) : Marking.Hom (weakUnits X) (weakUnits Y) :=
  Labels.arrowAt p.marked PUnit.unit

variable (u : Marking.Hom (weakUnits X) (weakUnits Y))

theorem preserves : (decode (X := X.val) (Y := Y.val) u.map).Marked := by
  intro a i t e
  cases a
  change (weakUnits Y).has i (((encode (decode (X := X.val) (Y := Y.val) u.map)).val _).app t)
  erw [encode_decode (X := X.val) (Y := Y.val) u.map]
  exact u.keep i t e

def lift : Globular.Arrow X Y := Globular.Arrow.pack (preserves u)

theorem marked_lift : marked (lift u) = u := by
  apply Marking.Hom.ext
  change encode (lift u).read = u.map
  unfold lift
  rw [Globular.Arrow.read_pack]
  exact encode_decode u.map

theorem lift_marked (p : Globular.Arrow X Y) : lift (marked p) = p := by
  apply Globular.Arrow.ext
  exact (Globular.Arrow.read_pack (X := X) (Y := Y) (preserves (marked p))).trans
    (decode_encode p.read)

end
end WeakUnits.Cells.Native.Decoding
