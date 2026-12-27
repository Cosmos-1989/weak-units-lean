module
public import WeakUnits.ExteriorArms

@[expose] public section

/-! # Strict loss on a protected arm for any proper vertical truncation -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

theorem incoming (p : Vt x y z) (a : Present y α) :
    0 < (weight D z α β).count x := by
  obtain ⟨j,h⟩ := a.feeds D
  obtain ⟨i,l,t⟩ := finish D x (p.vertical.2.1.symm ▸ h.bound_in)
  have u := nonempty t
  cases l with
  | nil => exact (Nat.lt_irrefl 0 u).elim
  | cons c l =>
    exact arm_pos (present t (List.mem_cons_self ..)) (.inl (h.prior p t (List.mem_cons_self ..)))

theorem outgoing (p : Vt x y z) (a : Present x β) :
    0 < (weight D z α β).count y := by
  obtain ⟨i,j,l,m,t⟩ := a.feeds D
  obtain ⟨k,n,h⟩ := start D y (p.vertical.2.1 ▸ (bound D x t).2)
  have u := nonempty h
  cases n with
  | nil => exact (Nat.lt_irrefl 0 u).elim
  | cons c n =>
    refine arm_pos (present h (List.mem_cons_self ..)) (.inr ?_)
    refine ⟨l,m,n,i,k,?_⟩
    rw [vertical D p]
    exact ⟨j,_,_,t,h,by rw [List.append_assoc,List.cons_append]⟩

theorem strictly_less (p : Subword x y) (s : Simple y) (e : number D x = number D y)
    (a : Seamless y) (t : 0 < number D y) (n : x ≠ y) : least D x < least D y := by
  obtain ⟨α,β,h,r⟩ := optimum s t
  have u := h.restrict p e
  rw [r]
  apply Nat.lt_of_le_of_lt (least_le u)
  rw [cut_weight p s u.first u.last]
  obtain ⟨b,c,q,k⟩ := (p.decompose a).resolve_left n
  let W := weight D y α β
  change W.count x < W.count y
  rw [W.add q]
  rcases k with k|k
  · exact Nat.lt_of_le_of_lt (k.nonincrease W)
      (Nat.lt_add_of_pos_right (outgoing q (u.last.up k)))
  exact Nat.lt_of_le_of_lt (k.nonincrease W)
    (Nat.lt_add_of_pos_left (incoming q (u.first.up k)))

end
end WeakUnits.Cells.Plane.Paths.Arms
