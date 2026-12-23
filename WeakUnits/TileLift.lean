module
public import WeakUnits.TileSampleExtension

@[expose] public section

/-! # From comparisons with a fixed endpoint to two-variable comparisons -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}


namespace Power
def slice (U : Power D e) {p : G.Cell} (u : UnitData p m) (v : G.src p = e) :
    Slice U U.state.p (U.state.F p) where
  val := U.eval p m
  face := U.state.unit.face
  base := U.state.act.face _ u.face
  start := rfl
  link := U.eval_link u v
  natural := U.eval_nat u v
  action := by
    intro s t r
    rw [U.state.unit.lam_id]
    exact U.eval_law u v r
end Power

structure Lift (U V : Power D e) (a b : G.Cell) where
  src : Slice U a b
  tgt : Slice V V.state.p b
  finish : G.tgt a = G.src V.state.p

namespace Lift
variable (H : Lift U V a b)

def φ : Form e := Form.make e fun s t =>
  (a ⊠ s ◇ H.tgt.val t)⁻ ≫ right V.state.p V.state.m a ⊠ (s ◇ t) ◇ b ≫ H.src.val (s ◇ t)

theorem head (r : Pair e s t) :
    a ⊠ s ◇ H.tgt.val t ∶ a ⊠ s ◇ V.state.p ⊠ t ◇ b ⟹ a ⊠ s ◇ V.state.F t :=
  (H.src.face.h r.fst).link.v (H.tgt.link r.snd r.endAt)

include H in
theorem tail (r : Pair e s t) :
    right V.state.p V.state.m a ⊠ (s ◇ t) ◇ b ∶ a ⊠ s ◇ V.state.p ⊠ t ◇ b ⟹ a ⊠ (s ◇ t) ◇ b := by
  have k := ((V.state.unit.rho H.src.face H.finish).h (r.fst.v r.snd).link).v H.src.base.link
  rwa [interchange H.finish r.mid,va] at k

theorem out (r : Pair e s t) : H.src.val (s ◇ t) ∶ a ⊠ (s ◇ t) ◇ b ⟹ U.state.F (s ◇ t) :=
  H.src.link (r.fst.v r.snd) ((tv s t).trans r.endAt)

theorem phi_link (r : Pair e s t) : H.φ.val s t ∶ a ⊠ s ◇ V.state.F t ⟹ U.state.F (s ◇ t) := by
  unfold φ
  rw [Form.at_pair _ r]
  exact (H.head r).symm.seq ((H.tail r).seq (H.out r))

theorem triangle (r : Pair e s t) :
    a ⊠ s ◇ H.tgt.val t ≫ H.φ.val s t =
    right V.state.p V.state.m a ⊠ (s ◇ t) ◇ b ≫ H.src.val (s ◇ t) := by
  have x := H.head r
  have y := (H.tail r).seq (H.out r)
  unfold φ
  rw [Form.at_pair _ r,← x.assoc x.symm y,x.undo,y.left]
end Lift

end
end WeakUnits.Tiles
