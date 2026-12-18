module
public import WeakUnits.SpineDescent

@[expose] public section

/-! # Restriction of a lifted spine recovers every edge, including the deleted slots -/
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

theorem restore (h : Compressed p) (d : u.Straightened p) (q : Map K (T.obj D))
    (r : read T D q = (descend h d).result) : read T A (q.thenMap (T.act p)) = u := by
  let f := descend h d
  have e (i) : (read T D q).point (atVertex p.outer i) = u.point i :=
    (congrArg (fun z : Row T D K => z.point (atVertex p.outer i)) r).trans (f.vertex i)
  apply ext
  · intro i
    refine Eq.trans ?_ (e i)
    exact Pasting.Map.ext fun t => (T.comp _ _ _).trans
      (congrArg (fun z => (T.act z).app (q.app t)) (vertex_mul p i.val _))
  intro i
  by_cases w : ∃ j, Cross p.outer i j
  · obtain ⟨j,v⟩ := w
    have a : ((read T D q).arrow j).thenMap (T.act (up (p.inner i j v))) = u.arrow i := by
      rw [r]
      exact f.column i j v
    refine Eq.trans ?_ a
    exact Pasting.Map.ext fun t => (T.comp _ _ _).trans
      ((congrArg (fun z => (T.act z).app (q.app t)) (kept_column h v)).trans
        (T.comp _ _ _).symm)
  obtain ⟨v,t⟩ := d i w
  have y : u.point i.castSucc = v := (u.left i).symm.trans
    ((congrArg (fun z => alongL (T := T) (x := A.slot i) z) t).trans (atLeft _ _))
  refine Eq.trans ?_ ((congrArg (fun z => z.thenMap (idle T (A.slot i)))
    ((e i.castSucc).trans y)).trans t.symm)
  exact Pasting.Map.ext fun s => (T.comp _ _ _).trans
    ((congrArg (fun z => (T.act z).app (q.app s)) (drop_column w)).trans (T.comp _ _ _).symm)

theorem retract (k : Adequate T) (h : Compressed p) (q : Map K (T.obj A))
    (m : (read T A q).Shifts p) :
    ∃ v : Map K (T.obj D), Homotopic q (v.thenMap (T.act p)) := by
  have d := finally_idle k m
  obtain ⟨v,r⟩ := lift k (descend h d).result
  exact ⟨v,lift_path k (motion k m) (initially k m) (restore h d v r).symm⟩

end Row

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
