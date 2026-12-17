module
public import WeakUnits.NestedWalls

@[expose] public section

/-! # A horizontal cut is specified by its input position -/
namespace WeakUnits.Interval.Column
open Theta Pasting Join
variable {C : Type} {A : Category C} {a : C} {p q : Column A a}

namespace Refines
variable (e : Refines p q)

theorem step {i} (hi : i < p.n) :
    e.map.atV i (Nat.le_of_lt hi) < e.map.atV (i+1) hi := by
  apply Nat.lt_of_le_of_ne (e.map.mono _ _ _ _ (Nat.le_succ _))
  intro h
  apply p.pos ⟨i,hi⟩
  rw [← e.value]
  exact (congrArg A.Idle (q.path.congr (i := e.map.atV i _) (j := e.map.atV (i+1) _)
    (a := e.map.mono i (i+1) _ hi (Nat.le_succ _)) (b := e.map.bound (i+1) hi) rfl h.symm
    (c := Nat.le_refl _) (d := e.map.bound _ (Nat.le_of_lt hi)))).mpr (q.path.idle _ _)

theorem bound (i hi) : i ≤ e.map.atV i hi := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt (ih (Nat.le_of_lt hi)) (e.step hi)

include e in
theorem le : p.n ≤ q.n := Nat.le_trans (e.bound p.n (Nat.le_refl _)) (e.map.bound _ _)

theorem tight (h : p.n = q.n) (i hi) : e.map.atV i hi = i := by
  have k (j) (a : j ≤ p.n) (b : i ≤ j) :
      e.map.atV i hi + (j-i) ≤ e.map.atV j a := by
    induction b with
    | refl => simp
    | @step j b ih =>
      have := ih (Nat.le_of_lt a)
      change _ ≤ e.map.atV (j+1) a
      have := e.step a
      omega
  have u := k p.n (Nat.le_refl _) hi
  have v := e.bound i hi
  have w := e.map.bound p.n (Nat.le_refl _)
  omega

include e in
theorem eq (h : p.n = q.n) : p = q := by
  rcases p with ⟨m,b,l,u⟩
  rcases q with ⟨n,c,t,v⟩
  change m = n at h
  subst n
  have k : e.map = Arrow.ident m := Arrow.ext fun i hi => e.tight rfl i hi
  have r : c.res e.map = b := e.value
  rw [k] at r
  have t : c = b := r
  cases t
  rfl

include e in
theorem antisymm (f : Refines q p) : p = q := e.eq (Nat.le_antisymm e.le f.le)

end Refines

variable (L : Length A) (p : Column A a)

def atCut (i) (hi) := L.rank (p.path.part 0 i (Nat.zero_le _) hi)

theorem start : p.atCut L 0 (Nat.zero_le _) = 0 := (L.zero _).mpr (p.path.idle _ _)
theorem stop : p.atCut L p.n (Nat.le_refl _) = L.rank a := congrArg L.rank p.total

theorem inc {i j} (h : i < j) (hj : j ≤ p.n) :
    p.atCut L i (Nat.le_of_lt (Nat.lt_of_lt_of_le h hj)) < p.atCut L j hj :=
  L.strict p.pos h hj

theorem mono {i j} (hi hj) : p.atCut L i hi ≤ p.atCut L j hj ↔ i ≤ j := by
  rcases Nat.lt_trichotomy i j with t|rfl|t
  · exact iff_of_true (Nat.le_of_lt (p.inc L t hj)) (Nat.le_of_lt t)
  · simp
  exact iff_of_false (Nat.not_le_of_gt (p.inc L t hi)) (Nat.not_le_of_gt t)

theorem ceiling (i hi) : p.atCut L i hi ≤ L.rank a :=
  (p.stop L) ▸ (p.mono L hi (Nat.le_refl _)).mpr hi

theorem gap (i : Fin p.n) : p.atCut L (i.val+1) i.isLt =
    p.atCut L i.val (Nat.le_of_lt i.isLt) + L.rank (p.path.edge i) :=
  L.add (p.path.join 0 i.val _ (Nat.zero_le _) (Nat.le_succ _) i.isLt)

def Marks (x : Nat) := ∃ i, ∃ h : i ≤ p.n, p.atCut L i h = x

theorem first : p.Marks L 0 := ⟨_,_,p.start L⟩
theorem last : p.Marks L (L.rank a) := ⟨_,_,p.stop L⟩

end WeakUnits.Interval.Column
