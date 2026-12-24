module
public import WeakUnits.HorizontalLemma

@[expose] public section

/-! # An algebraic description of independent row intervals in consecutive columns -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type}

open Band

open Panel

/-- A fragment may take different row intervals in two adjacent columns.
    Vertical restriction always keeps a single consecutive interval. -/
inductive Subword : Tile G → Tile G → Prop where
  | refl (x : Tile G) : Subword x x
  | left {axis x y z} : Product (free U.next G) axis x y z → Subword x z
  | right {axis x y z} : Product (free U.next G) axis x y z → Subword y z
  | trans {x y z} : Subword x y → Subword y z → Subword x z
  | pair {x y z a b c} : H x y z → H a b c → Subword x a → Subword y b → Subword z c

namespace Subword
variable {x y z : Tile G}

theorem nonincrease (p : Subword x y) (W : Weight G) : W.count x ≤ W.count y := by
  induction p with
  | refl => exact Nat.le_refl _
  | left h => rw [W.add h]; omega
  | right h => rw [W.add h]; omega
  | trans _ _ a b => exact Nat.le_trans a b
  | pair p q _ _ a b => rw [W.add p,W.add q]; exact Nat.add_le_add a b

theorem area_le (p : Subword x y) : area x ≤ area y := by
  rw [← Weight.total,← Weight.total]
  exact p.nonincrease _

theorem decompose (p : Subword x y) (k : Seamless y) :
    x = y ∨ ∃ a b, Vt a b y ∧ (Subword x a ∨ Subword x b) := by
  induction p with
  | refl => exact .inl rfl
  | left h =>
    cases h with
    | join q u v =>
      rcases Expression.direction q with rfl|rfl
      · exact (k (.join q u v)).elim
      exact .inr ⟨_,_,.join q u v,.inl (.refl _)⟩
  | right h =>
    cases h with
    | join q u v =>
      rcases Expression.direction q with rfl|rfl
      · exact (k (.join q u v)).elim
      exact .inr ⟨_,_,.join q u v,.inr (.refl _)⟩
  | trans f _ h i =>
    rcases i k with rfl|⟨a,b,q,e⟩
    · exact h k
    exact .inr ⟨a,b,q,e.imp f.trans f.trans⟩
  | pair _ q => exact (k q).elim

theorem on_map (p : Subword x y) {K : U.Ends → Type} (f : Subst G K) : Subword (f.act x) (f.act y) := by
  induction p with
  | refl => exact .refl _
  | left h => exact .left (f.products h)
  | right h => exact .right (f.products h)
  | trans _ _ a b => exact a.trans b
  | pair p q _ _ a b => exact .pair (f.products p) (f.products q) a b

end Subword

end
end WeakUnits.Cells.Plane
