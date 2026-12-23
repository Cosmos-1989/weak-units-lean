module
public import WeakUnits.StripProjection

@[expose] public section

/-! # Inserting an internal vertex into a strictly increasing ordinal map -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
namespace Insertion
variable {m n l k : Nat} {J : Cat} {X Y Z : Shape J} {S : Support J} {W : Wide J}

abbrev skipAt (i : Fin m) : Arrow m (m+1) := skip (n := m+1) i.castSucc

theorem skip_value (i : Fin m) (u : Nat) (w : u ≤ m) :
    (skipAt i).atV u w = if u ≤ i.val then u else u+1 := rfl

theorem skip_strict (i : Fin m) : Increasing (skipAt i) := by
  intro u v a b c
  rw [skip_value,skip_value]
  split <;> split <;> omega

theorem skip_active (i : Fin m) : Support.Ordinal.Active (skipAt i) :=
  ⟨rfl,ite_eq_right (Nat.not_le_of_gt i.isLt)⟩

def copyOf (i : Fin m) (j : Fin (m+1)) : Fin m :=
  ⟨if j.val ≤ i.val then j.val else j.val - 1,by split <;> omega⟩

theorem copied (i : Fin m) (j : Fin (m+1)) : Cross (skipAt i) (copyOf i j) j := by
  simp only [Cross,skip_value,copyOf]
  repeat' split
  all_goals omega

theorem of_copy {i k : Fin m} {j : Fin (m+1)} (h : Cross (skipAt i) k j) :
    copyOf i j = k := same_slot (copied i j) h

def Between (f : Arrow m n) (i : Fin m) (k : Nat) :=
  f.atV i.val (Nat.le_of_lt i.isLt) < k ∧ k < f.atV (i.val+1) i.isLt

variable {f : Arrow m n} {i : Fin m} (p : Increasing f) (c : Between f i k)

def extendedValue (f : Arrow m n) (i : Fin m) (k j : Nat) (h : j ≤ m+1) : Nat :=
  if b : j ≤ i.val then f.atV j (by omega)
  else if j = i.val+1 then k else f.atV (j-1) (by omega)

include p c in
theorem extended_strict (a b : Nat) (u : a ≤ m+1) (v : b ≤ m+1) (r : a < b) :
    extendedValue f i k a u < extendedValue f i k b v := by
  have t := c.1
  have s := c.2
  unfold extendedValue
  split
  · split
    · exact p _ _ _ _ r
    · split
      · exact Nat.lt_of_le_of_lt (f.mono _ _ _ _ (by omega)) t
      exact p _ _ _ _ (by omega)
  split
  · split
    · omega
    split
    · omega
    exact Nat.lt_of_lt_of_le s (f.mono _ _ _ _ (by omega))
  split
  · omega
  split
  · omega
  exact p _ _ _ _ (by omega)

def expand (p : Increasing f) (c : Between f i k) : Arrow (m+1) n where
  atV := extendedValue f i k
  bound u t := by
    unfold extendedValue
    split
    · exact f.bound _ _
    split
    · exact Nat.le_trans (Nat.le_of_lt c.2) (f.bound _ _)
    exact f.bound _ _
  mono a b u v r := by
    rcases Nat.eq_or_lt_of_le r with rfl|e
    · exact Nat.le_refl _
    exact Nat.le_of_lt (extended_strict p c a b u v e)

theorem expand_strict : Increasing (expand p c) := extended_strict p c

theorem inserted : (expand p c).atV (i.val+1) (Nat.le_succ_of_le i.isLt) = k := by
  simp [expand,extendedValue,Nat.not_succ_le_self]

theorem erase_new : (skipAt i).comp (expand p c) = f := by
  apply Arrow.ext
  intro j h
  simp only [Arrow.comp,skip_value,expand,extendedValue]
  repeat' split
  all_goals first | rfl | omega

theorem expand_active (a : Support.Ordinal.Active f) : Support.Ordinal.Active (expand p c) := by
  have z : Support.Ordinal.Active ((skipAt i).comp (expand p c)) := (erase_new p c).symm ▸ a
  have b := z.2
  unfold Arrow.last at b
  simp only [Arrow.comp,skip_value,ite_eq_right (Nat.not_le_of_gt i.isLt)] at b
  exact ⟨z.1,b⟩

theorem unique {g h : Arrow (m+1) n} (i : Fin m)
    (q : (skipAt i).comp g = (skipAt i).comp h)
    (u : g.atV (i.val+1) (Nat.le_succ_of_le i.isLt) =
      h.atV (i.val+1) (Nat.le_succ_of_le i.isLt)) : g = h := by
  apply Arrow.ext
  intro j hj
  have r (l) (hl : l ≤ m) := congrArg (fun t : Arrow m n => t.atV l hl) q
  by_cases e : j ≤ i.val
  · have t := r j (by omega)
    simp only [Arrow.comp,skip_value,ite_eq_left e] at t
    exact t
  by_cases w : j = i.val+1
  · subst j
    exact u
  have t := r (j-1) (by omega)
  have b : ¬ j-1 ≤ i.val := by omega
  have hj' : j-1+1 = j := by omega
  simp only [Arrow.comp,skip_value,ite_eq_right b] at t
  simpa only [hj'] using t

end Insertion

end
end WeakUnits.Cells.Plane
