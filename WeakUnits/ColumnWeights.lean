module
public import WeakUnits.CollapseDescent

@[expose] public section

/-! # The rank change under deletion of a terminal column or a single inner step -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

open Support.Wreath
section
variable {C : Cat} {S : Support C} {U V : Shape C} {m : Nat}

theorem sum_erase (v w : Nat → Nat) (k : Fin m) (u : v k.val = 0)
    (b : ∀ j, j < k.val → v j = w j)
    (a : ∀ j, k.val < j → j < m → v j = w (j-1)) :
    sum v m = sum w (m-1) := by
  have h (r) (t : r ≤ m) :
      sum v r = if r ≤ k.val then sum w r else sum w (r-1) := by
    induction r with
    | zero => simp [sum]
    | succ r ih =>
      rw [sum,ih (by omega)]
      rcases Nat.lt_trichotomy r k.val with l|l|l
      · rw [ite_eq_left (by omega),ite_eq_left (by omega),b r l,sum]
      · rw [ite_eq_left (by omega),ite_eq_right (by omega),l,u,Nat.add_zero]
        rfl
      · rw [ite_eq_right (by omega),ite_eq_right (by omega),a r l (by omega)]
        change _ = sum w r
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
        rfl
  exact (h m (Nat.le_refl _)).trans (ite_eq_right (by omega))

theorem sum_step (v w : Nat → Nat) (k : Fin m) (u : v k.val = w k.val + 1)
    (e : ∀ j, j < m → j ≠ k.val → v j = w j) :
    sum v m = sum w m + 1 := by
  have h (r) (t : r ≤ m) :
      sum v r = sum w r + if r ≤ k.val then 0 else 1 := by
    induction r with
    | zero => simp [sum]
    | succ r ih =>
      rw [sum,sum,ih (by omega)]
      by_cases l : r = k.val
      · rw [l,u]
        split <;> split <;> omega
      rw [e r (by omega) l]
      split <;> split <;> omega
  rw [h m (Nat.le_refl _),ite_eq_right (by omega)]

theorem retained (i : Fin m) (j : Fin (m-1)) :
    (old i j).val = if j.val < i.val then j.val else j.val+1 := by
  have h := (live i j).2
  simp only [Cross,erase] at h
  split <;> split at h <;> (try split at h) <;> omega

theorem erase_size (i : Fin U.len) (h : S.size (U.slot i) = 0) :
    size S U = size S (shorter U i) + 1 := by
  have w := sum_erase (weight S U) (weight S (shorter U i)) i
  have a : sum (weight S U) U.len = sum (weight S (shorter U i)) (U.len-1) := by
    apply w
    · unfold weight
      rw [dite_eq_left i.isLt]
      exact h
    · intro j l
      have u : j < U.len-1 := by omega
      have e : old i ⟨j,u⟩ = ⟨j,by omega⟩ := Fin.ext
        ((retained i ⟨j,u⟩).trans (ite_eq_left l))
      simp only [weight,shorter,dite_eq_left (show j < U.len by omega),dite_eq_left u,e]
    · intro j l k
      have u : j-1 < U.len-1 := by omega
      have e : old i ⟨j-1,u⟩ = ⟨j,k⟩ := by
        apply Fin.ext
        rw [retained]
        dsimp
        split <;> omega
      simp only [weight,shorter,dite_eq_left k,dite_eq_left u,e]
  unfold size
  rw [a]
  rw [show (shorter U i).len = U.len-1 from rfl]
  have := i.isLt
  omega

theorem column_size {a b : Fin m → C.Obj} (i : Fin m)
    (e : S.size (a i) = S.size (b i) + 1)
    (h : ∀ j, j ≠ i → a j = b j) :
    size S ⟨m,a⟩ = size S ⟨m,b⟩ + 1 := by
  unfold size
  rw [Nat.add_assoc]
  apply congrArg (Nat.add m)
  apply sum_step _ _ i
  · simp only [weight,dite_eq_left i.isLt,e]
  intro j hj ne
  simp only [weight,dite_eq_left hj,h ⟨j,hj⟩ (fun v => ne (congrArg Fin.val v))]

end

end Quotients
end
end WeakUnits.Theta.Dimension
