module
public import WeakUnits.SlotDeletion

@[expose] public section

/-! # Descent of straightened spine labels through repeated vertices -/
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

namespace Row
variable {p : Hom A D} {u : Row T A K}

theorem adjacent (d : u.Straightened p) (i : Fin A.len)
    (v : atVertex p.outer i.castSucc = atVertex p.outer i.succ) :
    u.point i.castSucc = u.point i.succ :=
  (u.left i).symm.trans (((d i (lost_iff.mpr v)).equal).trans (u.right i))

theorem interval (d : u.Straightened p) (i j : Vtx A.len) (a : i ≤ j)
    (v : atVertex p.outer i = atVertex p.outer j) : u.point i = u.point j := by
  obtain ⟨j,t⟩ := j
  change i.val ≤ j at a
  induction j with
  | zero =>
    have e : i = ⟨0,t⟩ := Fin.ext (Nat.eq_zero_of_le_zero a)
    rw [e]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le a with w|w
    · exact congrArg u.point (Fin.ext w)
    let b : Fin A.len := ⟨j,Nat.le_of_lt_succ t⟩
    have e : atVertex p.outer i = atVertex p.outer b.castSucc :=
      Fin.le_antisymm (Ordinal.monotone p.outer (Nat.le_of_lt_succ w))
        (v.symm ▸ (Ordinal.monotone p.outer (i := b.castSucc) (j := b.succ) (Nat.le_succ _)))
    exact (ih b.castSucc.isLt e (Nat.le_of_lt_succ w)).trans
      (adjacent d b (e.symm.trans v))

theorem same (d : u.Straightened p) (i j : Vtx A.len)
    (v : atVertex p.outer i = atVertex p.outer j) : u.point i = u.point j := by
  rcases Nat.le_total i.val j.val with h|h
  · exact interval d i j h v
  exact (interval d j i h v.symm).symm

theorem on_retained {f : C.hom x y} (s : Straight C x y f)
    (g : Map K (T.obj (susp x))) :
    ∃ e : Map K (T.obj (susp y)), e.thenMap (T.act (up f)) = g ∧
      alongL (x := y) (T := T) e = alongL (x := x) (T := T) g ∧
      alongR (x := y) (T := T) e = alongR (x := x) (T := T) g := by
  cases s
  refine ⟨g,?_,rfl,rfl⟩
  rw [up_unit]
  exact Pasting.Map.ext fun _ => T.ident _

structure Descent (u : Row T A K) (p : Hom A D) where
  result : Row T D K
  vertex : ∀ i, result.point (atVertex p.outer i) = u.point i
  column : ∀ i j (v : Cross p.outer i j),
    (result.arrow j).thenMap (T.act (up (p.inner i j v))) = u.arrow i

def descend (h : Compressed p) (d : u.Straightened p) : Descent u p := by
  let pts (i : Vtx D.len) := u.point (h.onto i).choose
  have eq (i) : pts (atVertex p.outer i) = u.point i := same d _ _ (h.onto _).choose_spec
  have e (j : Fin D.len) : ∃ f : Map K (T.obj (susp (D.slot j))),
      (∀ i (v : Cross p.outer i j), f.thenMap (T.act (up (p.inner i j v))) = u.arrow i) ∧
      alongL (T := T) (x := D.slot j) f = pts j.castSucc ∧
      alongR (T := T) (x := D.slot j) f = pts j.succ := by
    obtain ⟨i,v⟩ := Support.Ordinal.onto (Ordinal.active h.onto) j
    obtain ⟨f,z,l,r⟩ := on_retained (T := T) (h.retained i j v) (u.arrow i)
    refine ⟨f,?_,l.trans ((u.left i).trans ?_),r.trans ((u.right i).trans ?_)⟩
    · intro k w
      obtain rfl := same_slot v w
      exact z
    · exact (eq _).symm.trans (congrArg pts (Ordinal.slot h.onto v).1)
    exact (eq _).symm.trans (congrArg pts (Ordinal.slot h.onto v).2)
  exact ⟨⟨pts,fun j => (e j).choose,fun j => (e j).choose_spec.2.1,
    fun j => (e j).choose_spec.2.2⟩,eq,fun i j => (e j).choose_spec.1 i⟩

end Row

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
