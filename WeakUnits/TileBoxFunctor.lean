module
public import WeakUnits.TileBoxBoundaries

@[expose] public section

/-! # The two lower operations preserve top composition -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}
namespace Box
variable {x y z i j : T.Box}

theorem h_mul (p : x.cod = y.d) (q : i.cod = j.d) :
    (x.mul y).h (i.mul j) = (x.h i).mul (y.h j) := by
  have u := product p
  have w := product q
  generalize x.mul y = a at u ⊢
  generalize i.mul j = b at w ⊢
  cases u <;> cases w
  · exact (mul_blank _ _).symm
  · exact (mul_blank _ _).symm
  · exact (mul_blank _ _).symm
  rw [h_node,h_node,h_node,mul_node,Bifunctor.iso_seq]

theorem v_mul (p : x.cod = y.d) (q : i.cod = j.d) :
    (x.mul y).v (i.mul j) = (x.v i).mul (y.v j) := by
  have u := product p
  have w := product q
  generalize x.mul y = a at u ⊢
  generalize i.mul j = b at w ⊢
  cases u <;> cases w
  · exact (mul_blank _ _).symm
  · exact (mul_blank _ _).symm
  · exact (mul_blank _ _).symm
  rename_i p₁ q₁ a b c f g r s u v w h k
  by_cases z : q₁ = r
  · subst r
    rw [v_node,v_node,v_node,mul_node,Bifunctor.iso_seq]
  simp only [Box.v,dite_eq_right z,mul_blank]

end Box
end Frame

end
end WeakUnits.Tiles
