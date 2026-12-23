module
public import WeakUnits.TransportAxis

@[expose] public section

/-! # Objects and column restrictions of the rectangular comparison -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Full

open Unital.Extension.Pin (unital_spine)
variable {Y Z : Pre (delta C)}

open Pasting (StringDiagram)
open Boundary (closed good tests)
open Unital.Extension.Pin (unitStep)
variable {X : Pre (wreath C)} {S : Support C}
    (p : Transform (sample X) Y)

def atZero (X : Pre (wreath C)) (t : C.Obj) : SimpIso (X.obj (pt C)) (X.obj (block 0 t)) where
  to := X.act ((wreath C).last _)
  inv := X.act (Strings.vertex (block 0 t) 0 (Nat.zero_le _))
  left z := (X.comp _ _ z).trans ((congrArg (fun f => (X.act (x := pt C) (y := pt C) f).app z)
    (((wreath C).unique _).trans ((wreath C).unique _).symm)).trans (X.ident z))
  right z := (X.comp _ _ z).trans ((congrArg (fun f => (X.act (x := block 0 t) (y := block 0 t) f).app z)
    (Hom.ext (Arrow.ext fun _ hi => Nat.eq_zero_of_le_zero hi |>.symm)
      fun i => Fin.elim0 i)).trans (X.ident z))

def objectsAt (t : C.Obj) := (atZero X t).to.thenMap (p.val (0,t))

theorem objects_zero (t : C.Obj) :
    (objectsAt p C.pt).thenMap (Fixed.constant (rows Y) t) = objectsAt p t := by
  apply Map.ext
  intro n z
  have e := p.natural (x := (0,t)) (y := (0,C.pt)) (Arrow.ident 0,C.last t)
    ((atZero X C.pt).to.app z)
  refine e.symm.trans (congrArg (p.val (0,t)).app ?_)
  exact (X.comp (uniform (Arrow.ident 0) (C.last t)) ((wreath C).last _) z).trans
    (congrArg (fun f => (X.act (x := block 0 t) (y := pt C) f).app z) ((wreath C).unique _))

theorem objects_vertex (t : C.Obj) (i : Fin (a+1)) (z : (X.obj (block a t)).obj n) :
    (objectsAt p t).app ((X.act (Strings.vertex (block a t) i.val (Nat.le_of_lt_succ i.isLt))).app z) =
      (vread (rows Y) t i).app ((p.val (a,t)).app z) := by
  have e := p.natural (x := (0,t)) (y := (a,t)) (Arrow.pick i,C.unit t) z
  refine Eq.trans (congrArg (p.val (0,t)).app ?_) e
  exact (X.comp ((wreath C).last (block 0 t)) (Strings.vertex (block a t) i.val (Nat.le_of_lt_succ i.isLt)) z).trans
    (congrArg (fun f => (X.act (x := block 0 t) (y := block a t) f).app z)
      (Hom.ext rfl fun i => Fin.elim0 i))

theorem column_step (t : C.Obj) (j : Fin a) :
    column (block a t) j = uniform (unitStep j).val (C.unit t) :=
  by
    refine Hom.ext (arrow_ext rfl rfl) ?_
    intro i k h _
    obtain rfl := edge_unique j h
    rfl


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
