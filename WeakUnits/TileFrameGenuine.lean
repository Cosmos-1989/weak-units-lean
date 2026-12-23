module
public import WeakUnits.TileFrameGenerator
public import WeakUnits.BandArrows

@[expose] public section

/-! # Excluding extra symbols from all balanced bands -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}


namespace Generator
variable (L : T.Laws) {I : Units T} {e : T.Obj} (E : Generator I e)

include E in
theorem unblank (P : Band (I.domain L) (G := grid L) e) (p q : T.Obj) :
    P.cell ≠ Box.blank p q := by
  let Q : Band (I.domain L) e := ⟨P.tgt,P.src,(E.free L).choose P.tgt P.src⟩
  have j : P.tgt = Q.src := rfl
  have k := Band.loop (E.free L) (P.seq Q) ((Band.seq_src j).trans (Band.seq_tgt j).symm)
  rw [Band.seq_cell j] at k
  change I.mark (Box.v P.cell Q.cell) at k
  intro w
  erw [w,Box.v_blank] at k
  obtain ⟨_,_,_,h⟩ := k
  cases h

include E in
theorem genuine (P : Band (I.domain L) (G := grid L) e) {p q : T.Obj}
    (x : Box.src P.cell = p) (y : Box.tgt P.cell = q) :
    ∃ t : (T.hom p q).Obj, P.cell = point t :=
  (face_cases L P.tile.strip.face x y).resolve_left (E.unblank L P p q)
end Generator

end Frame

end
end WeakUnits.Tiles
