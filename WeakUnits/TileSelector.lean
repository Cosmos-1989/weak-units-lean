module
public import WeakUnits.TileLengths

@[expose] public section

/-! # A strict three-dimensional selector on all positive powers -/
namespace WeakUnits.Tiles
noncomputable section
variable {G : Grid} {D : Domain G}

namespace Free
variable (E : Free D) {i j k l r s : Nat}

theorem same {a : E.Arrows i j} {b : E.Arrows k l} (p : i = k) (q : j = l)
    (w : a.val = b.val) : HEq a b := by
  cases p
  cases q
  exact heq_of_eq (Subtype.ext w)

def selector : PowerSelector D (G.src E.p) where
  word i := (E.pow i).obj
  start := rfl
  prod i j := by rw [pow_mul,Action.mul_obj]
  S := E.Arrows
  gen := E.generate
  v := E.seq
  h := E.tensor
  va a b c := Subtype.ext (Band.seq_assoc (E.meets a b) (E.meets b c))
  ha a b c := E.same (by omega) (by omega) Band.tensor_assoc
  exchange a b c d := Subtype.ext (Band.exchange (E.meets a b) (E.meets c d)).symm
  val a := a.val.cell
  face a := a.val.tile.strip.face
  src a := a.val.tile.strip.start.trans (congrArg Action.obj a.property.1)
  tgt a := a.val.tile.strip.finish.trans (congrArg Action.obj a.property.2)
  loop a := Band.loop E _ (a.property.1.trans a.property.2.symm)
  vert a b := Band.seq_cell (E.meets a b)
  hor _ _ := rfl
  top a b := Band.top E _ _ (E.parallel a b)
  link a b := Band.link E (E.parallel a b)
  one a := Band.top_id E a.val
  mul a b c := Band.top_seq E (E.parallel a b) (E.parallel b c)
  top_v a b c d := Band.top_v E (E.parallel a b) (E.parallel c d) (E.meets a c)
  top_h a b c d := Band.top_h E (E.parallel a b) (E.parallel c d)
end Free

/-- A cancellable marked generator with a weakly invertible reduction
of its square admits a strict system on all positive powers. -/
theorem power_selector (E : Free D) : Nonempty (PowerSelector D (G.src E.p)) := by
  exact ⟨E.selector⟩

end
end WeakUnits.Tiles
