module
public import WeakUnits.TileWhiskers

@[expose] public section

/-! # Local unitors obtained by cancellation -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

theorem va (a b c : G.Cell) : (a ◇ b) ◇ c = a ◇ b ◇ c := G.v_assoc _ _ _
theorem ha (a b c : G.Cell) : (a ⊠ b) ⊠ c = a ⊠ b ⊠ c := G.h_assoc _ _ _
theorem interchange (e : G.tgt a = G.src b) (d : G.tgt c = G.src f) :
    (a ◇ b) ⊠ (c ◇ f) = a ⊠ c ◇ b ⊠ f := G.interchange e d
theorem sv (a b : G.Cell) : G.src (a ◇ b) = G.src a := G.sv _ _
theorem tv (a b : G.Cell) : G.tgt (a ◇ b) = G.tgt b := G.tv _ _
theorem sh (a b : G.Cell) : G.src (a ⊠ b) = G.src a ⊛ G.src b := G.sh _ _
theorem th (a b : G.Cell) : G.tgt (a ⊠ b) = G.tgt a ⊛ G.tgt b := G.th _ _

def left (p m a : G.Cell) : G.Cell := by
  classical
  exact if t : ∃ f, (f ∶ p ◇ a ⟹ a) ∧ p ◇ f = m ◇ a then t.choose else a

def right (p m a : G.Cell) : G.Cell := by
  classical
  exact if t : ∃ f, (f ∶ a ◇ p ⟹ a) ∧ f ◇ p = a ◇ m then t.choose else a

variable {p q : G.Cell}
namespace UnitData
variable (u₀ : UnitData p m)
include u₀

theorem left_lift (h : Face a) (e : G.src a = G.src p) :
    (left p m a ∶ p ◇ a ⟹ a) ∧ p ◇ left p m a = m ◇ a := by
  have k := u₀.reduce.v h.link
  rw [va] at k
  have r := (u₀.left (u₀.face.v h) h (G.sv p a) e (G.tv p a)).onto k
  unfold left
  rw [dite_eq_left r]
  exact r.choose_spec

theorem right_lift (h : Face a) (e : G.tgt a = G.src p) :
    (right p m a ∶ a ◇ p ⟹ a) ∧ right p m a ◇ p = a ◇ m := by
  have k := h.link.v u₀.reduce
  rw [← va] at k
  have r := (u₀.right (h.v u₀.face) h ((G.tv a p).trans u₀.loop) e (G.sv a p)).onto k
  unfold right
  rw [dite_eq_left r]
  exact r.choose_spec

theorem lam (h : Face a) (e : G.src a = G.src p) : left p m a ∶ p ◇ a ⟹ a :=
  (u₀.left_lift h e).1

theorem rho (h : Face a) (e : G.tgt a = G.src p) : right p m a ∶ a ◇ p ⟹ a :=
  (u₀.right_lift h e).1

theorem lam_unique (e : G.src a = G.src p) (k : f ∶ p ◇ a ⟹ a) (r : p ◇ f = m ◇ a) :
    left p m a = f :=
  (u₀.left k.dom k.cod (G.sv _ _) e (G.tv _ _)).cancel (u₀.lam k.cod e) k
    ((u₀.left_lift k.cod e).2.trans r.symm)

theorem rho_unique (e : G.tgt a = G.src p) (k : f ∶ a ◇ p ⟹ a) (r : f ◇ p = a ◇ m) :
    right p m a = f :=
  (u₀.right k.dom k.cod ((G.tv a p).trans u₀.loop) e (G.sv a p)).cancel (u₀.rho k.cod e) k
    ((u₀.right_lift k.cod e).2.trans r.symm)

end UnitData

end
end WeakUnits.Tiles
