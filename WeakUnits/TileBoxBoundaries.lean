module
public import WeakUnits.TileBoxActions

@[expose] public section

/-! # Lower boundaries of the groupoid operations -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}
namespace Box
variable {x y z i j : T.Box}

theorem src_h (x y : T.Box) : (x.h y).src = T.prod x.src y.src := by cases x <;> cases y <;> rfl
theorem tgt_h (x y : T.Box) : (x.h y).tgt = T.prod x.tgt y.tgt := by cases x <;> cases y <;> rfl

theorem bounds_v (x y : T.Box) : (x.v y).src = x.src ∧ (x.v y).tgt = y.tgt := by
  by_cases k : x.tgt = y.src
  · cases x <;> cases y <;> cases k <;> try exact ⟨rfl,rfl⟩
    rw [v_node]
    exact ⟨rfl,rfl⟩
  rw [off k]
  exact ⟨rfl,rfl⟩

theorem src_v (x y : T.Box) : (x.v y).src = x.src := (bounds_v x y).1
theorem tgt_v (x y : T.Box) : (x.v y).tgt = y.tgt := (bounds_v x y).2
theorem src_d (x : T.Box) : x.d.src = x.src := by cases x <;> rfl
theorem tgt_d (x : T.Box) : x.d.tgt = x.tgt := by cases x <;> rfl
theorem src_c (x : T.Box) : x.cod.src = x.src := by cases x <;> rfl
theorem tgt_c (x : T.Box) : x.cod.tgt = x.tgt := by cases x <;> rfl

theorem lower_h (x y : T.Box) :
    (x.h y).d = x.d.h y.d ∧ (x.h y).cod = x.cod.h y.cod := by
  cases x <;> cases y <;> try exact ⟨rfl,rfl⟩
  simp only [h_node,d,cod,point,Bifunctor.iso_id,true_and]

theorem lower_v (x y : T.Box) :
    (x.v y).d = x.d.v y.d ∧ (x.v y).cod = x.cod.v y.cod := by
  by_cases k : x.tgt = y.src
  · cases x <;> cases y <;> cases k <;> try exact ⟨rfl,rfl⟩
    simp only [v_node,d,cod,point,Bifunctor.iso_id,true_and]
  have a : x.d.tgt ≠ y.d.src := by rw [tgt_d,src_d]; exact k
  have b : x.cod.tgt ≠ y.cod.src := by rw [tgt_c,src_c]; exact k
  rw [off k,off a,off b,src_d,tgt_d,src_c,tgt_c]
  exact ⟨rfl,rfl⟩

end Box
end Frame

end
end WeakUnits.Tiles
