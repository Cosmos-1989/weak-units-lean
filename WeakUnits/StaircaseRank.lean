module
public import WeakUnits.StaircaseOrder

@[expose] public section

/-! # The rank and the attaching subobject of a maximal path -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Walk
variable {P Q : Walk d m} {f : Arrow k d} {t : Arrow k m} {w : Arrow k (d+m)}

open Support.Wreath (sum_segment sum_strict)

def weight (P : Walk d m) (i : Nat) := if h : i ≤ d+m then P.y.atV i h else 0

def rank (P : Walk d m) := Support.Wreath.sum P.weight (d+m+1)

theorem Le.weight (a : P.Le Q) (i : Nat) : P.weight i ≤ Q.weight i := by
  unfold Walk.weight
  split
  · exact a _ _
  exact Nat.le_refl _

theorem Le.rank (a : P.Le Q) : P.rank ≤ Q.rank := by
  have h := sum_segment (v := P.weight) (w := Q.weight) (n := d+m+1) (a := 0)
    (fun i _ => by rw [Nat.zero_add]; exact a.weight i)
  rw [Nat.zero_add] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

theorem Le.eq (a : P.Le Q) (r : Q.rank ≤ P.rank) : P = Q := by
  have hy : P.y = Q.y := by
    apply Arrow.ext
    intro i hi
    have p := sum_strict (v := P.weight) (w := Q.weight) (n := d+m+1)
      (fun j _ => a.weight j) (Nat.le_antisymm a.rank r) i (Nat.lt_succ_of_le hi)
    simpa only [Walk.weight,dite_eq_left hi] using p
  have hx : P.x = Q.x := by
    apply Arrow.ext
    intro i hi
    have t := P.sum i hi
    rw [hy] at t
    exact Nat.add_right_cancel (t.trans (Q.sum i hi).symm)
  cases P; cases Q; cases hx; cases hy; rfl

theorem coordinates {P : Walk d m} (w : Arrow k (d+m)) (i hi) :
    (w.comp P.x).atV i hi + (w.comp P.y).atV i hi = w.atV i hi :=
  P.sum _ (w.bound _ _)

theorem along (P : Walk d m) (w : Arrow k (d+m)) : P.Fits (w.comp P.x) (w.comp P.y) :=
  fun i h => P.sum_congr _ _ (coordinates w i h)

theorem earlier (h : P.rank = a) :
    (∃ Q : Walk d m, Q.rank < a ∧ Q.Fits (w.comp P.x) (w.comp P.y)) ↔
      ∃ j, j ≤ d+m ∧ P.Turn j ∧ misses w j := by
  constructor
  · rintro ⟨Q,r,s⟩
    apply Classical.byContradiction
    intro z
    have k : P.Le Q := by
      apply turns_le
      intro i hi b
      have e : ∃ l hl, w.atV l hl = i := by
        apply Classical.byContradiction
        exact fun g => z ⟨i,hi,b,fun l hl v => g ⟨l,hl,v⟩⟩
      obtain ⟨l,hl,rfl⟩ := e
      exact Nat.le_of_eq (s.index _ _ hi (coordinates w l hl)).symm
    exact Nat.not_lt_of_ge (h ▸ k.rank) r
  rintro ⟨j,hj,b,c⟩
  let Q := through (w.comp P.x) (w.comp P.y)
  refine ⟨Q,?_,covers _ _⟩
  rw [← h]
  apply Nat.lt_of_not_ge
  intro t
  have e : Q = P := (P.along w).controls.eq t
  have v : atTime (w.comp P.x) (w.comp P.y) j hj = P.y.atV j hj :=
    congrArg (fun R : Walk d m => R.y.atV j hj) e
  obtain ⟨_,y,x,u⟩ := b
  have p := P.sum j hj
  have g := driven (w.comp P.x) (w.comp P.y) j hj
  rw [v] at g
  rcases g with s|⟨i,hi,s,l⟩
  · omega
  change P.y.atV j hj ≤ j-P.x.atV (w.atV i hi) (w.bound i hi) at l
  exact c i hi (u _ (w.bound i hi) (by omega) s)

end Walk
end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
