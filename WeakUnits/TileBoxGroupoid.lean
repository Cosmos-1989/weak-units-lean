module
public import WeakUnits.TileBox

@[expose] public section

/-! # Groupoid identities and cancellation on actual invertible cells -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}


theorem iso_ext {C : Category} {x y : C.Obj} {f g : Iso C x y} (h : f.to = g.to) : f = g := by
  have k := g.cancel (f := f.inv) (g := g.inv) (by rw [g.counit,← h,f.counit])
  cases f
  cases g
  cases h
  cases k
  rfl

namespace Box
variable {x y z i j : T.Box}

theorem left (x : T.Box) : x.d.mul x = x := by
  cases x with
  | blank => exact mul_blank _ _
  | @node p q a b f =>
    rw [d,point,mul_node,iso_ext (show ((Iso.refl a).trans f).to = f.to from (T.hom p q).left _)]

theorem right (x : T.Box) : x.mul x.cod = x := by
  cases x with
  | blank => exact mul_blank _ _
  | @node p q a b f =>
    rw [cod,point,mul_node,iso_ext (show (f.trans (.refl b)).to = f.to from (T.hom p q).right _)]

theorem undo (x : T.Box) : x.mul x.inv = x.d := by
  cases x with
  | blank => exact mul_blank _ _
  | @node p q a b f =>
    rw [inv,mul_node,d,point,iso_ext (show (f.trans f.symm).to = (Iso.refl a).to from f.unit)]

theorem redo (x : T.Box) : x.inv.mul x = x.cod := by
  cases x with
  | blank => exact mul_blank _ _
  | @node p q a b f =>
    rw [inv,mul_node,cod,point,iso_ext (show (f.symm.trans f).to = (Iso.refl b).to from f.counit)]

theorem assoc (h : x.cod = y.d) (k : y.cod = z.d) :
    (x.mul y).mul z = x.mul (y.mul z) := by
  cases x <;> cases y <;> cases z <;> cases h <;> cases k
  · rw [mul_blank]
  rw [mul_node,mul_node,mul_node,mul_node]
  exact congrArg node (iso_ext (Category.assoc _ _ _ _))

theorem mul_dom (h : x.cod = y.d) : (x.mul y).d = x.d := by
  have k := product h
  generalize x.mul y = u at k ⊢
  cases k <;> rfl

theorem mul_cod (h : x.cod = y.d) : (x.mul y).cod = y.cod := by
  have k := product h
  generalize x.mul y = u at k ⊢
  cases k <;> rfl
end Box

end Frame

end
end WeakUnits.Tiles
