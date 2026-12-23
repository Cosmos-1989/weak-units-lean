module
public import WeakUnits.TileLinks

@[expose] public section

/-! # Functorial whiskering by an identity top cell -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}


namespace Face
variable (p : Face a)
include p

theorem one : a ≫ a = a := p.link.left

theorem left_v (q : f ∶ b ⟹ c) (t : g ∶ c ⟹ k) :
    a ◇ (f ≫ g) = a ◇ f ≫ a ◇ g := by rw [← p.link.v_seq p.link q t,p.one]

theorem right_v (q : f ∶ b ⟹ c) (t : g ∶ c ⟹ k) :
    (f ≫ g) ◇ a = f ◇ a ≫ g ◇ a := by rw [← q.v_seq t p.link p.link,p.one]

theorem left_h (q : f ∶ b ⟹ c) (t : g ∶ c ⟹ k) :
    a ⊠ (f ≫ g) = a ⊠ f ≫ a ⊠ g := by rw [← p.link.h_seq p.link q t,p.one]

theorem right_h (q : f ∶ b ⟹ c) (t : g ∶ c ⟹ k) :
    (f ≫ g) ⊠ a = f ⊠ a ≫ g ⊠ a := by rw [← q.h_seq t p.link p.link,p.one]
end Face

def Full (e : G.Cell → G.Cell) (a b : G.Cell) : Prop :=
  ∀ {f}, f ∶ e a ⟹ e b → ∃ g, (g ∶ a ⟹ b) ∧ e g = f

def Faithful (e : G.Cell → G.Cell) (a b : G.Cell) : Prop :=
  ∀ {f g}, f ∶ a ⟹ b → g ∶ a ⟹ b → e f = e g → f = g

structure Fully (e : G.Cell → G.Cell) (a b : G.Cell) : Prop where
  onto : Full e a b
  cancel : Faithful e a b

structure Regular (p : G.Cell) : Prop where
  face : Face p
  loop : G.tgt p = G.src p
  left : ∀ {a b}, Face a → Face b → G.src a = G.src p → G.src b = G.src p → G.tgt a = G.tgt b →
    Fully (fun f => p ◇ f) a b
  right : ∀ {a b}, Face a → Face b → G.tgt a = G.src p → G.tgt b = G.src p → G.src a = G.src b →
    Fully (fun f => f ◇ p) a b

structure UnitData (p m : G.Cell)  : Prop extends Regular p where
  reduce : m ∶ p ◇ p ⟹ p

end
end WeakUnits.Tiles
