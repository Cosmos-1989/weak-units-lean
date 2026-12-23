module
public import WeakUnits.TileBoxGroupoid

@[expose] public section

/-! # The lower products and their values on matching inputs -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}

namespace Box
variable {x y z i j : T.Box}

def h : T.Box → T.Box → T.Box
  | node f, node g => node (T.hor.iso f g)
  | x, y => blank (T.prod x.src y.src) (T.prod x.tgt y.tgt)

def v : T.Box → T.Box → T.Box := by
  classical
  exact fun x y => match x,y with
    | @node _ p q a b f, @node _ r s l m g =>
      if i : q = r then
        node (T.vert.iso f (show Iso (T.hom q s)
          (i.symm ▸ l) (i.symm ▸ m) from i.symm ▸ g))
      else blank p s
    | x, y => blank x.src y.tgt

theorem h_node (f : Iso (T.hom p q) a b) (g : Iso (T.hom r s) l m) :
    (node f).h (node g) = node (T.hor.iso f g) := rfl

theorem v_node {l m : (T.hom q r).Obj} (f : Iso (T.hom p q) a b) (g : Iso (T.hom q r) l m) :
    (node f).v (node g) = node (T.vert.iso f g) := by
  simp [v]

theorem h_blank (p q : T.Obj) (x : T.Box) :
    (blank p q).h x = blank (T.prod p x.src) (T.prod q x.tgt) := by cases x <;> rfl
theorem blank_h (p q : T.Obj) (x : T.Box) :
    x.h (blank p q) = blank (T.prod x.src p) (T.prod x.tgt q) := by cases x <;> rfl
theorem v_blank (p q : T.Obj) (x : T.Box) : (blank p q).v x = blank p x.tgt := by cases x <;> rfl
theorem blank_v (p q : T.Obj) (x : T.Box) : x.v (blank p q) = blank x.src q := by cases x <;> rfl

theorem off (d : x.tgt ≠ y.src) : x.v y = blank x.src y.tgt := by
  cases x with
  | blank => apply v_blank
  | @node p q a b f =>
    cases y with
    | blank => apply blank_v
    | @node r s l m g =>
      change q ≠ r at d
      simp only [v,dite_eq_right d,src,tgt]
end Box

end Frame

end
end WeakUnits.Tiles
