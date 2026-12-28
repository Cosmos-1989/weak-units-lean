module
public import WeakUnits.LabelledChains

@[expose] public section

/-! # Composites of adjacent arrows in the nerve of a large category -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative)
open Tamsamani Transfer
open Classical
noncomputable section
variable {A : Relative.{1,0}} {I : Type} {U : I → A.Obj} {m k l : Nat}

namespace Route
variable {p : Fin (m+1) → A.Obj}

abbrev Links (A : Relative.{1,0}) {m : Nat} (p : Fin (m+1) → A.Obj) :=
  ∀ j : Fin m, A.Hom (p j.castSucc) (p j.succ)
variable (e : Links A p)

def along (i : Fin (m+1)) : ∀ j : Fin (m+1), i ≤ j → A.Hom (p i) (p j) :=
  Fin.induction
    (fun h => by
      have q : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
      subst i
      exact A.one _)
    (fun j prev h => if r : i = j.succ then r ▸ A.one (p i)
      else A.mul (prev (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h (fun t => r (Fin.ext t))))) (e j))

theorem empty (i : Fin (m+1)) : along e i i (Fin.le_refl _) = A.one (p i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j _ =>
    unfold along
    rw [Fin.induction_succ,dite_eq_left rfl]

theorem extend {i : Fin (m+1)} {j : Fin m} (h : i ≤ j.castSucc) :
    along e i j.succ (Nat.le.step h) = A.mul (along e i j.castSucc h) (e j) := by
  unfold along
  have q : i ≠ j.succ := by
    intro r
    subst i
    exact Nat.not_succ_le_self j.val h
  rw [Fin.induction_succ,dite_eq_right q]
  rfl

theorem adjacent (j : Fin m) : along e j.castSucc j.succ (Nat.le_succ j.val) = e j := by
  rw [extend e (Fin.le_refl _),empty,A.left]

theorem law {i j t : Fin (m+1)} (h : i ≤ j) (v : j ≤ t) :
    A.mul (along e i j h) (along e j t v) = along e i t (Fin.le_trans h v) := by
  induction t using Fin.induction with
  | zero =>
    have q : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero v)
    subst j
    rw [empty,A.right]
  | succ t ih =>
    by_cases q : j = t.succ
    · subst j
      rw [empty,A.right]
    have d : j ≤ t.castSucc := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne v (fun r => q (Fin.ext r)))
    rw [extend e d,extend e (Fin.le_trans h d),← A.assoc,ih d]

end Route
end
end WeakUnits.Rezk.Kan.MG
