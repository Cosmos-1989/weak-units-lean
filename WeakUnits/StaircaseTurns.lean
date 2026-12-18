module
public import WeakUnits.LatticeWalk

@[expose] public section

/-! # Every row and column survives simultaneous removal of the descending turns -/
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

def Turn (P : Walk d m) (i : Nat) : Prop :=
  ∃ h, 0 < P.y.atV i h ∧ P.x.atV i h < d ∧
    ∀ b hb, P.x.atV b hb ≤ P.x.atV i h → P.y.atV i h ≤ P.y.atV b hb → b = i

theorem first (P : Walk d m) : P.x.first = 0 ∧ P.y.first = 0 :=
  Nat.add_eq_zero_iff.mp (P.sum 0 (Nat.zero_le _))

theorem last (P : Walk d m) : P.x.last = d ∧ P.y.last = m := by
  have z : P.x.last + P.y.last = d+m := P.sum _ _
  have := P.x.last_le
  have := P.y.last_le
  omega

theorem x_survives (P : Walk d m) : Survives P.x P.Turn := by
  intro a l
  by_cases z : a = 0
  · refine ⟨0,_,P.first.1.trans z.symm,?_⟩
    rintro ⟨_,g,_⟩
    exact Nat.ne_of_lt g P.first.2.symm
  let R (i) := ∃ h, P.x.atV i h < a
  have r : R 0 := ⟨Nat.zero_le _,Nat.lt_of_le_of_lt (Nat.le_of_eq P.first.1) (Nat.pos_of_ne_zero z)⟩
  obtain ⟨i,hi,⟨_,s⟩,v⟩ := max_in R (d+m) ⟨0,Nat.zero_le _,r⟩
  have h : i+1 ≤ d+m := by
    apply Nat.lt_of_le_of_ne hi
    rintro rfl
    exact Nat.not_lt_of_ge l (Nat.lt_of_le_of_lt (Nat.le_of_eq P.last.1.symm) s)
  have q : ¬ P.x.atV (i+1) h < a := fun e => Nat.not_succ_le_self i (v _ h ⟨h,e⟩)
  have p := P.sum i hi
  have t := P.sum (i+1) h
  have y := P.y.mono i (i+1) hi h (Nat.le_succ _)
  refine ⟨i+1,h,by omega,?_⟩
  rintro ⟨_,_,_,u⟩
  exact Nat.ne_of_lt (Nat.lt_succ_self i) (u i hi (by omega) (by omega))

theorem y_survives (P : Walk d m) : Survives P.y P.Turn := by
  intro b l
  by_cases z : b = m
  · refine ⟨d+m,_,P.last.2.trans z.symm,?_⟩
    rintro ⟨_,_,g,_⟩
    exact Nat.ne_of_lt g P.last.1
  let R (i) := ∃ h, P.y.atV i h ≤ b
  have r : R 0 := ⟨_,Nat.le_trans (Nat.le_of_eq P.first.2) (Nat.zero_le _)⟩
  obtain ⟨i,hi,⟨_,s⟩,v⟩ := max_in R (d+m) ⟨0,Nat.zero_le _,r⟩
  have h : i+1 ≤ d+m := by
    apply Nat.lt_of_le_of_ne hi
    rintro rfl
    exact z (Nat.le_antisymm l (Nat.le_trans (Nat.le_of_eq P.last.2.symm) s))
  have q : ¬ P.y.atV (i+1) h ≤ b := fun e => Nat.not_succ_le_self i (v _ h ⟨h,e⟩)
  have p := P.sum i hi
  have t := P.sum (i+1) h
  have x := P.x.mono i (i+1) hi h (Nat.le_succ _)
  refine ⟨i,hi,by omega,?_⟩
  rintro ⟨_,_,_,u⟩
  exact Nat.ne_of_lt (Nat.lt_succ_self i) (u _ h (by omega) (by omega)).symm

end Walk
end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
