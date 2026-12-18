module
public import WeakUnits.SpineMotion

@[expose] public section

/-! # A section of a padded map and its effect on every column -/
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

namespace Repetition

open Ordinal (size old fresh down)
variable {a b c : Term S}

variable {T X : Pre (wreath C)}

open Pasting.Track (slab plug stationary)
open Outer (ob arr one dom cod)

variable {p : Hom A D} {i : Fin A.len} {j : Fin D.len}

theorem split (h : Padded p) : ∃ s : Hom D A, mul s p = Theta.unit D := by
  let s (i) := (h.onto i).choose
  have w (i) : atVertex p.outer (s i) = i := (h.onto i).choose_spec
  have l (i j) (t : i < j) : s i < s j := Ordinal.reflect p.outer (by rw [w,w]; exact t)
  obtain ⟨v,_,e⟩ := h.cartesian (Ordinal.arrowOf s l) (Theta.unit D) (Ordinal.by_vtx w)
  exact ⟨v,e⟩

theorem lost_iff :
    Lost p.outer i ↔ atVertex p.outer i.castSucc = atVertex p.outer i.succ := by
  constructor
  · intro h
    apply Fin.ext
    refine Nat.le_antisymm (Ordinal.monotone p.outer (i := i.castSucc) (j := i.succ)
      (Nat.le_succ _)) (Nat.le_of_not_gt ?_)
    intro e
    let j : Fin D.len := ⟨_,Nat.lt_of_lt_of_le e
      (Nat.le_of_lt_succ (atVertex p.outer i.succ).isLt)⟩
    exact h ⟨j,Nat.le_refl _,e⟩
  rintro h ⟨j,u,v⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (congrArg Fin.val h.symm)) u) v

theorem drop_column (l : Lost p.outer i) :
    mul (column A i) p = mul ((wreath C).last (susp (A.slot i)))
      (vertex D (atVertex p.outer i.castSucc).val
        (Nat.le_of_lt_succ (atVertex p.outer i.castSucc).isLt)) :=
  constant_iff _ (congrArg Fin.val (lost_iff.mp l).symm)

theorem kept_column (h : Compressed p) (v : Cross p.outer i j) :
    mul (column A i) p = mul (up (p.inner i j v)) (column D j) := by
  rw [up_column]
  refine Hom.ext (Arrow.ext fun k hk => ?_) ?_
  · have t : k ≤ 1 := hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact congrArg Fin.val (Ordinal.slot h.onto v).1
    exact congrArg Fin.val (Ordinal.slot h.onto v).2
  intro z k u d
  obtain rfl := edge_unique j d
  obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (component (column A i) p (0 : Fin 1) i j (hit_edge _ _) v u).trans (C.left _)

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
