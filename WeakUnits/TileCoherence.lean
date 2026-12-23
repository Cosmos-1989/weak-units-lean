module
public import WeakUnits.TileUnitors

@[expose] public section

/-! # Naturality and the triangle identity forced by cancellation -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

variable {p q : G.Cell}
namespace UnitData
variable (u₀ : UnitData p m)
include u₀

theorem lam_mul (ha : Face a) (hb : Face b) (e : G.src a = G.src p) :
    left p m (a ◇ b) = left p m a ◇ b := by
  apply u₀.lam_unique ((sv _ _).trans e)
  · have t := (u₀.lam ha e).v hb.link
    rwa [va] at t
  rw [← va,(u₀.left_lift ha e).2,va]

theorem rho_mul (ha : Face a) (hb : Face b) (e : G.tgt b = G.src p) :
    right p m (a ◇ b) = a ◇ right p m b := by
  apply u₀.rho_unique ((tv _ _).trans e)
  · have t := ha.link.v (u₀.rho hb e)
    rwa [← va] at t
  rw [va,(u₀.right_lift hb e).2,va]

theorem lam_nat (k : f ∶ a ⟹ b) (e : G.src a = G.src p) :
    p ◇ f ≫ left p m b = left p m a ≫ f := by
  have u := u₀.lam k.dom e
  have v := u₀.lam k.cod (k.src.trans e)
  apply (u₀.left u.dom k.cod (sv _ _) (k.src.trans e) ((tv p a).trans k.tgt.symm)).cancel
    ((u₀.face.link.v k).seq v) (u.seq k)
  dsimp only
  rw [u₀.face.left_v (u₀.face.link.v k) v,u₀.face.left_v u k,
    (u₀.left_lift k.cod (k.src.trans e)).2,(u₀.left_lift k.dom e).2,← va]
  exact (u₀.reduce.v_slide k).symm

theorem rho_nat (k : f ∶ a ⟹ b) (e : G.tgt a = G.src p) :
    f ◇ p ≫ right p m b = right p m a ≫ f := by
  have u := u₀.rho k.dom e
  have v := u₀.rho k.cod (k.tgt.trans e)
  apply (u₀.right u.dom k.cod ((tv a p).trans u₀.loop) (k.tgt.trans e)
    ((sv a p).trans k.src.symm)).cancel ((k.v u₀.face.link).seq v) (u.seq k)
  dsimp only
  rw [u₀.face.right_v (k.v u₀.face.link) v,u₀.face.right_v u k,
    (u₀.right_lift k.cod (k.tgt.trans e)).2,(u₀.right_lift k.dom e).2,va]
  exact k.v_slide u₀.reduce

theorem triangle (h : Face a) (k : Face b) (e : G.tgt a = G.src p) (s : G.src b = G.src p) :
    right p m a ◇ b = a ◇ left p m b := by
  have l := u₀.lam k s
  have r := u₀.rho h e
  have u := (r.dom.link.v l)
  have v := r.v k.link
  have w := h.link.v l
  rw [← va] at w
  apply u.cancel_left v w
  rw [← r.v_slide l]
  have z : right p m a ◇ p ◇ b = (a ◇ p) ◇ left p m b := by
    rw [← va,(u₀.right_lift h e).2,va,va,(u₀.left_lift k s).2]
  rw [z]

end UnitData

end
end WeakUnits.Tiles
