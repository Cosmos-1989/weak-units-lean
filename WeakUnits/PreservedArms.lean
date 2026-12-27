module
public import WeakUnits.PaddedExtremes

@[expose] public section

/-! # Exact preservation of both protected families of arms -/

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

abbrev policy (x : Tile G) (α β : Sigma G) := Shield.policy (widths E) x α β
abbrev padded (x : Tile G) (α β : Sigma G) (M : Nat) :=
  (pad (policy x α β M)).act x

theorem protected_arm (s : Simple x)
    (h : Shield.Arm (widths E) (padded x α β M) (lifted α) (lifted β) a) :
    ∃ γ, a = lifted γ ∧ Shield.Arm (widths E) x α β γ := by
  rcases h with h|h
  · obtain ⟨g,r,v⟩ := front s (Shield.initial _ _ _ _ _)
      (fun _ k => Shield.arm _ _ _ _ _ (.inl k)) h
    exact ⟨g,r,.inl v⟩
  obtain ⟨g,r,v⟩ := back s (Shield.final _ _ _ _ _)
    (fun _ k => Shield.arm _ _ _ _ _ (.inr k)) h
  exact ⟨g,r,.inr v⟩

theorem lifted_pair (M : Nat) (h : Shield.Pair (widths E) x α β) :
    Shield.Pair (widths E) (padded x α β M) (lifted α) (lifted β) := by
  refine ⟨simple_pad _ h.simple,h.left,h.right,ordered _ h.order,?_⟩
  intro a t
  obtain ⟨g,rfl,k⟩ := protected_arm h.simple t
  exact h.unary_arm k

theorem equal_total (M : Nat) (h : Shield.Pair (widths E) x α β) :
    total (widths E) (padded x α β M) (lifted α) (lifted β) = total (widths E) x α β := by
  refine Nat.le_antisymm ?_ (all_increase _ _ _ _)
  unfold total
  rw [← inherited _ (policy x α β M) x]
  apply compare
  intro a _
  by_cases v : Shield.Arm (widths E) (padded x α β M) (lifted α) (lifted β) a
  · obtain ⟨g,rfl,w⟩ := protected_arm h.simple v
    refine Nat.le_of_eq ((ite_eq_left v).trans ?_)
    exact (ite_eq_left w).symm
  exact Nat.le_trans (Nat.le_of_eq (ite_eq_right v)) (Nat.zero_le _)

theorem invariant (M : Nat) (h : Shield.Pair (widths E) x α β)
    (m : total (widths E) x α β = least (widths E) x) :
    least (widths E) (padded x α β M) = least (widths E) x :=
  Nat.le_antisymm
    (Nat.le_trans (least_le (of_pair (lifted_pair M h))) (Nat.le_of_eq ((equal_total M h).trans m)))
    (grows _ h.simple)

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
