module
public import WeakUnits.CombineEquivalence

@[expose] public section

/-! # The induction step for homotopy density of positive rectangles -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

variable (F : Index V W) (S : Shape C)

theorem factor_interval :
    (intervalUnit A F S).seq (readDiagram A F S).induce =
      ((A.spine S).seq (familyMap A F S)).seq (combine A F S) := by
  apply Over.Hom.ext
  intro n t
  refine Bar.Diagram.Base.Section.ext rfl (Bar.Cone.ext fun p u =>
    Record.ext (Record.ext ?_ (fun i => ?_)) (fun j => ?_))
  · exact (A.fixed p.first.val.arrow p.first.val.pos _).trans ((A.proj S).natural u t)
  · exact (read_point p.first.val.arrow p.first.val.pos (lookup i.property) ((P.obj S).act u t)).trans
      ((atPoint P S i.val).natural u t)
  exact (read_column p.first.val.arrow p.first.val.pos (interval p.first)
    (hit j.property) ((P.obj S).act u t)).trans
    (congrArg ((SpaceEdge P).act (columnArrow j.property) (column_positive j.property)).app
      ((atColumn P S j.val).natural u t))

theorem dense_next (r : Points F S) (s : A.Spinal S)
    (h : ∀ m t, A.Spinal (block m (F.obj t)))
    (k : ∀ t, Pasting.KanFibration (A.endpoint (F.obj t)))
    (d : ∀ j, A.suspended.Dense F (S.slot j)) :
    A.Dense (next F) S := by
  apply (dense_iff A F S).mpr
  refine Over.Equiv.right (b := (readDiagram A F S).induce)
    (.of_trivial (split_intervals A F S h)) ?_
  rw [factor_interval]
  exact Over.Equiv.comp (Over.Equiv.comp (.of_trivial s) (family_equiv A F S d))
    (combine_equiv A r k)

end
end Rect
end Positive
end WeakUnits.Theta
