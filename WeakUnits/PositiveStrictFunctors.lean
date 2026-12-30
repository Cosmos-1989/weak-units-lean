module
public import WeakUnits.StrictNerveInversion
public import WeakUnits.PositiveNerveSums

@[expose] public section

/-! # Strict functors are exactly the positive transformations, in every finite dimension -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Positive Cells.Native.Union Tower
noncomputable section
variable {n : Nat} {X Y : Globular n}
def root (u : Mor (Raw.nerve X) (Raw.nerve Y)) :
    Map (FaceMap.ident (initial n)) X.system Y.system where
  atShape t :=
    ⟨fun | .unit, x => (u.val t).app (m := 0) x, fun p => False.elim p⟩
  natural := by
    intro t s a g h v
    cases a
    exact u.natural (n := 0) g h v

def encode (p : Raw.Map X Y) : Mor (Raw.nerve X) (Raw.nerve Y) :=
  p.onNerve.mor PUnit.unit

def decode (u : Mor (Raw.nerve X) (Raw.nerve Y)) : Raw.Map X Y :=
  (full (root u)).choose

theorem encode_decode (u : Mor (Raw.nerve X) (Raw.nerve Y)) :
    encode (decode u) = u := by
  have e : (decode u).onNerve = root u := (full (root u)).choose_spec
  unfold encode
  rw [e]
  apply Mor.ext
  intro t k v
  exact ((u.val t).natural (Pasting.Arrow.drop k) v).symm

theorem decode_encode (p : Raw.Map X Y) : decode (encode p) = p := by
  apply faithful
  exact (full (root (encode p))).choose_spec.trans
    (map_ext fun _ a _ => by cases a; rfl)

theorem unique (u : Mor (Raw.nerve X) (Raw.nerve Y)) :
    ∃ p : Raw.Map X Y, encode p = u ∧ ∀ q, encode q = u → q = p :=
  ⟨decode u, encode_decode u, fun q e => (decode_encode q).symm.trans (congrArg decode e)⟩

end
end WeakUnits.Cells.Native.Decoding
