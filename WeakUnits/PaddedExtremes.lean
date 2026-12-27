module
public import WeakUnits.InheritedCounts

@[expose] public section

/-! # The branch order is unchanged and the minimum arm count cannot fall -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel Ribbon PathCode Ribbon.Adjoin Wiring.Address
open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x y z : Tile G} {α β γ δ : Sigma G} {i j k M : Nat}
    {p q : Alphabet.Word (two G)}
noncomputable section

namespace Padding
variable {R : Amount G} {u v w : Tile (Adjoin G)} {e : Sigma E}
    {a b c : Sigma (Adjoin G)} {d f : Bool} {h m n : Nat} {q : Piece (paths E)}

theorem reflects (s : Simple x) (h : Earlier (widths E) ((pad R).act x) (lifted α) (lifted β)) :
    Earlier (widths E) x α β := by
  have t := h
  obtain ⟨u,v,w,i,j,p⟩ := t
  obtain ⟨m,g,e⟩ := recover p
  have a : α ∈ m := (e.contains _).mp (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
  have b : β ∈ m := (e.contains _).mp (List.mem_append.mpr (.inr
    (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_cons_self ..)))))))
  obtain ⟨l,r,rfl⟩ := List.append_of_mem a
  have t : Path (widths E) x (l ++ α :: r) := ⟨_,_,g⟩
  rcases List.mem_append.mp b with b|b
  · exact (Earlier.irrefl (simple_pad R s) _
      (Earlier.trans (simple_pad R s) h (ordered R (earlier_left t b)))).elim
  rcases List.mem_cons.mp b with rfl|b
  · exact (Earlier.irrefl (simple_pad R s) _ h).elim
  exact earlier_right t b

theorem old_branch (h : branch (widths E) a) :
    ∃ α, a = lifted α ∧ branch (widths E) α := by
  rcases a with ⟨w,g⟩
  cases g with
  | old g => exact ⟨⟨_,g⟩,rfl,h⟩
  | extra b d h' i e =>
    have u := (no_branch (widths E) (extra b d h' i e)).mpr ⟨rfl,rfl⟩
    exact (Nat.zero_ne_one (u.symm.trans h)).elim

theorem persists (R : Amount G) :
    Present ((pad R).act x) (lifted α) ↔ Present x α := by
  unfold Present
  rw [multiplicity]

theorem pull_pair (s : Simple x)
    (h : Ends (widths E) ((pad R).act x) (lifted α) (lifted β)) :
    Ends (widths E) x α β :=
  ⟨s,(persists R).mp h.first,(persists R).mp h.last,h.left,h.right,
    h.comparable.imp (Expands.unique_old _ _).mp (reflects s),
    fun _ v => h.unary_arm (arm_old R v)⟩

theorem grows (R : Amount G) (s : Simple x) :
    least (widths E) x ≤ least (widths E) ((pad R).act x) := by
  rcases Nat.eq_zero_or_pos (number (widths E) x) with h|h
  · rw [no_branches h]; exact Nat.zero_le _
  have t := Nat.lt_of_lt_of_eq h ((pad R).number_image _ (controlled R).count x).symm
  obtain ⟨a,b,d,e⟩ := optimum (simple_pad R s) t
  obtain ⟨α,rfl,_⟩ := old_branch d.left
  obtain ⟨β,rfl,_⟩ := old_branch d.right
  rw [e]
  exact Nat.le_trans (least_le (pull_pair s d)) (all_increase R _ _ _)

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
