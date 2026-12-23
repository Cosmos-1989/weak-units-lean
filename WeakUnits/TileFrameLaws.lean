module
public import WeakUnits.TileBoxFunctor

@[expose] public section

/-! # Extending the strict laws to unmatched boundary data -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}


structure Laws (T : Frame) : Prop where
  h : ∀ {p q r s t u : T.Obj}
    {a b : (T.hom p q).Obj} {c d : (T.hom r s).Obj} {l m : (T.hom t u).Obj}
    (f : Iso (T.hom p q) a b) (g : Iso (T.hom r s) c d) (k : Iso (T.hom t u) l m),
    Box.node (T.hor.iso (T.hor.iso f g) k) = Box.node (T.hor.iso f (T.hor.iso g k))
  v : ∀ {p q r s : T.Obj}
    {a b : (T.hom p q).Obj} {c d : (T.hom q r).Obj} {l m : (T.hom r s).Obj}
    (f : Iso (T.hom p q) a b) (g : Iso (T.hom q r) c d) (k : Iso (T.hom r s) l m),
    Box.node (T.vert.iso (T.vert.iso f g) k) = Box.node (T.vert.iso f (T.vert.iso g k))
  exchange : ∀ {p q r s t u : T.Obj} {a b : (T.hom p q).Obj} {c d : (T.hom q r).Obj}
    {l m : (T.hom s t).Obj} {x y : (T.hom t u).Obj}
    (f : Iso (T.hom p q) a b) (g : Iso (T.hom q r) c d)
    (k : Iso (T.hom s t) l m) (z : Iso (T.hom t u) x y),
    Box.node (T.hor.iso (T.vert.iso f g) (T.vert.iso k z)) =
      Box.node (T.vert.iso (T.hor.iso f k) (T.hor.iso g z))

namespace Laws
open Box
variable (L : T.Laws) {x y z i j : T.Box}
include L

theorem horizontal (x y z : T.Box) : (x.h y).h z = x.h (y.h z) := by
  cases x <;> cases y <;> cases z
  all_goals first | exact L.h _ _ _ | simp only [h_blank,blank_h,src_h,tgt_h,T.assoc] <;> simp only [src,tgt,T.assoc]

theorem vertical (x y z : T.Box) : (x.v y).v z = x.v (y.v z) := by
  by_cases a : x.tgt = y.src
  · by_cases b : y.tgt = z.src
    · cases x <;> cases y <;> cases z <;> cases a <;> cases b
      all_goals first
        | rw [v_node,v_node,v_node,v_node]; exact L.v _ _ _
        | simp only [v_blank,blank_v,src_v,tgt_v] <;> rfl
    have c : (x.v y).tgt ≠ z.src := by rw [tgt_v]; exact b
    rw [off c,off b,blank_v,src_v]
  have b : x.tgt ≠ (y.v z).src := by rw [src_v]; exact a
  rw [off a,v_blank,off b,tgt_v]

theorem square (a : x.tgt = y.src) (b : i.tgt = j.src) :
    (x.v y).h (i.v j) = (x.h i).v (y.h j) := by
  cases x <;> cases y <;> cases i <;> cases j <;> cases a <;> cases b
  all_goals first
    | rw [v_node,v_node,h_node,h_node,h_node,v_node]; exact L.exchange _ _ _ _
    | simp only [v_blank,blank_v,h_blank,blank_h,src_h,tgt_h,src_v,tgt_v] <;> rfl
end Laws

end Frame

end
end WeakUnits.Tiles
