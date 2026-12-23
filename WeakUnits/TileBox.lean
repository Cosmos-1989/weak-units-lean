module
public import WeakUnits.TileFrame

@[expose] public section

/-! # The groupoid of invertible cells with the extra symbols -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}

namespace Box
variable {x y z i j : T.Box}

def src : T.Box → T.Obj
  | blank p _ => p
  | @node _ p _ _ _ _ => p

def tgt : T.Box → T.Obj
  | blank _ q => q
  | @node _ _ q _ _ _ => q

def d : T.Box → T.Box
  | blank p q => blank p q
  | @node _ _ _ x _ _ => point x

def cod : T.Box → T.Box
  | blank p q => blank p q
  | @node _ _ _ _ y _ => point y

def inv : T.Box → T.Box
  | blank p q => blank p q
  | node f => node f.symm

inductive Product : T.Box → T.Box → T.Box → Prop
  | blank (p q : T.Obj) : Product (.blank p q) (.blank p q) (.blank p q)
  | node {p q : T.Obj} {a b c : (T.hom p q).Obj} (f : Iso (T.hom p q) a b)
      (g : Iso (T.hom p q) b c) : Product (.node f) (.node g) (.node (f.trans g))

theorem Product.unique (h : Product x y z) (k : Product x y i) : z = i := by
  cases h <;> cases k <;> rfl

theorem exists_product (h : x.cod = y.d) : ∃ z, Product x y z := by
  cases x <;> cases y <;> cases h
  · exact ⟨_,.blank _ _⟩
  exact ⟨_,.node _ _⟩

def mul (x y : T.Box) : T.Box := by
  classical
  exact if v : ∃ z, Product x y z then v.choose else x

theorem product (h : x.cod = y.d) : Product x y (x.mul y) := by
  unfold mul
  rw [dite_eq_left (exists_product h)]
  exact (exists_product h).choose_spec

theorem Product.eq (u : Product x y z) : x.mul y = z :=
  (product (by cases u <;> rfl)).unique u

theorem mul_blank (p q : T.Obj) : (blank (T := T) p q).mul (blank p q) = blank p q :=
  (Product.blank p q).eq
theorem mul_node (f : Iso (T.hom p q) a b) (g : Iso (T.hom p q) b c) :
    (node f).mul (node g) = node (f.trans g) := (Product.node f g).eq
end Box

end Frame

end
end WeakUnits.Tiles
