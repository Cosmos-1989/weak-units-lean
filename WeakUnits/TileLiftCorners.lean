module
public import WeakUnits.TileLiftNatural

@[expose] public section

/-! # Commuting the unit constraints across a lifted comparison -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {D : Domain G} {e : G.Obj} {A B C X Y Z : State D e}
  {s t q i j : G.Cell}
variable {U V W M N L : Power D e}

namespace Lift
variable (H : Lift U V a b)

include H
theorem corner : left U.state.p U.state.m a ◇ V.state.p ≫ right V.state.p V.state.m a =
    U.state.p ◇ right V.state.p V.state.m a ≫ left U.state.p U.state.m a := by
  have k := U.state.unit.lam_nat (V.state.unit.rho H.src.face H.finish)
    ((sv a _).trans H.src.start)
  rw [U.state.unit.lam_mul H.src.face V.state.unit.face H.src.start] at k
  exact k.symm

theorem corner_pre (hs : Face s) (i : G.tgt s = G.src t) (r : Pair e t q) :
    left U.state.p U.state.m a ⊠ (s ◇ t) ◇ V.state.p ⊠ q ◇ b ≫
      right V.state.p V.state.m a ⊠ ((s ◇ t) ◇ q) ◇ b =
    U.state.p ⊠ s ◇ right V.state.p V.state.m a ⊠ (t ◇ q) ◇ b ≫
      left U.state.p U.state.m a ⊠ (s ◇ t ◇ q) ◇ b := by
  have l := U.state.unit.lam H.src.face H.src.start
  have u := V.state.unit.rho H.src.face H.finish
  have w := l.finish.trans ((tv _ _).trans H.finish)
  have y := U.state.unit.loop.trans (u.start.trans ((sv _ _).trans H.src.start)).symm
  have x := (hs.v r.fst).v r.snd
  have z := U.state.unit.face.link.v u
  have h := l.v V.state.unit.face.link
  rw [va] at h
  rw [← va,← interchange w ((tv _ _).trans r.mid),
    ← va (U.state.p ⊠ s),← interchange y (i.trans (sv _ _).symm),
    ← va s t q,← H.src.base.right_v (h.h x.link) (u.h x.link),
    ← H.src.base.right_v (z.h x.link) (l.h x.link),← x.right_h h u,← x.right_h z l,H.corner]

theorem corner_post (i : G.tgt s = G.src t) (r : Pair e t q) :
    right V.state.p V.state.m a ⊠ (s ◇ t) ◇ V.state.p ⊠ q ◇ b =
    a ⊠ s ◇ V.state.m ⊠ (t ◇ q) ◇ b := by
  have u := V.state.unit.rho H.src.face H.finish
  have w := u.finish.trans ((tv _ _).trans V.state.unit.loop)
  have z := H.finish.trans (V.state.unit.reduce.start.trans (sv _ _)).symm
  rw [← va,← interchange w ((tv _ _).trans r.mid),
    ← va (a ⊠ s),← interchange z (i.trans (sv _ _).symm),
    (V.state.unit.right_lift H.src.face H.finish).2,va s]

end Lift

end
end WeakUnits.Tiles
