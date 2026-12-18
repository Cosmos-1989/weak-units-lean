module
public import WeakUnits.RepetitionBlocks

@[expose] public section

/-! # The ordered sum of nonempty vertex blocks -/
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
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Ordinal (arrowOf arrowOf_inc by_vtx)
variable {d : Nat} {x y z : Vtx d → Nat}

def offset (x : Vtx d → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => offset x i + (if h : i < d+1 then x ⟨i,h⟩ else 0) + 1

theorem next (x : Vtx d → Nat) (i : Vtx d) :
    offset x (i.val+1) = offset x i.val + x i + 1 := by
  rw [offset,dite_eq_left i.isLt]

theorem before (x : Vtx d → Nat) (i : Vtx d) {j} (h : i.val < j) :
    offset x i.val + x i < offset x j := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|w
    · exact Nat.lt_of_succ_le (Nat.le_of_eq (next x i).symm)
    exact Nat.lt_of_lt_of_le (ih w) (by rw [offset]; omega)

def length (x : Vtx d → Nat) := offset x (d+1) - 1

def pos (x : Vtx d → Nat) (i : Vtx d) (v : Vtx (x i)) : Vtx (length x) :=
  ⟨offset x i.val + v.val,by
    unfold length
    have h := before x i i.isLt
    omega⟩

theorem separated (x : Vtx d → Nat) {i j : Vtx d} (h : i < j)
    (u : Vtx (x i)) (v : Vtx (x j)) : pos x i u < pos x j v :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ u.isLt) (offset x i.val))
    (Nat.lt_of_lt_of_le (before x i (j := j.val) h) (Nat.le_add_right _ _))

theorem same (x : Vtx d → Nat) (i : Vtx d) (u v : Vtx (x i)) :
    pos x i u < pos x i v ↔ u < v :=
  ⟨Nat.lt_of_add_lt_add_left,fun h => Nat.add_lt_add_left h _⟩

theorem locate (x : Vtx d → Nat) {j} (a : j ≤ d+1) (l : Nat) (b : l < offset x j) :
    ∃ i : Vtx d, ∃ v : Vtx (x i), offset x i.val + v.val = l := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    by_cases t : l < offset x j
    · exact ih (Nat.le_of_succ_le a) t
    let i : Vtx d := ⟨j,a⟩
    rw [show offset x (j+1) = offset x j + x i + 1 from next x i] at b
    exact ⟨i,⟨l - offset x j,by omega⟩,Nat.add_sub_of_le (Nat.le_of_not_gt t)⟩

theorem covers (x : Vtx d → Nat) (v : Vtx (length x)) : ∃ i u, pos x i u = v := by
  have p := before x (0 : Vtx d) (Nat.zero_lt_succ d)
  have h : v.val < offset x (d+1) := by
    have w : 1 ≤ offset x (d+1) := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) p
    exact Nat.lt_of_lt_of_eq v.isLt (Nat.sub_add_cancel w)
  obtain ⟨i,u,l⟩ := locate x (Nat.le_refl _) _ h
  exact ⟨i,u,Fin.ext l⟩


end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
