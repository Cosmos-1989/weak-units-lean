module
public import WeakUnits.RecognitionRows

@[expose] public section

/-! # Recovering all outer identity tests from marked representatives -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

noncomputable section
open Unital (outer)
open Unital.Repetition (disk)
open Pasting.Degeneracy (inject)
open Disks (globes)
variable {X D T : Pre (theta (n+1))} {P : Space (site (n+1))}
    {A : Marking (globes (n+1)) P}

open Outer (ob arr one CompleteSegal)
open Pasting.ComponentsOf (Closed)
variable (A : Marking (globes (n+1)) P) (p : Mor P (restrict (site (n+1)) D))

abbrev units (D : Pre (theta (n+1))) :=
  Unital.marks (outer (theta n)) (disk (theta n)) D

def CoversUnits : Prop :=
  ∀ x : (ob D).obj 0, ∃ v, A.has (0 : Fin (n+1)) v ∧
    (arr D).cls ((p.val _).app v) = (arr D).cls ((one D).app x)

theorem detects_zero (k : CoversUnits A p)
    (r : ((restrict (outer (theta n)) D).maps (restrict (outer (theta n)) T)).obj 0)
    (e : (A.valid T).has ((restrictLabel p T).app r)) :
    ((units D).valid T).has r := by
  rintro i _ ⟨x,rfl⟩
  obtain ⟨v,h,g⟩ := k x
  obtain ⟨c,l⟩ := e _ v h
  let f : Map (arr D) (arr T) :=
    ⟨fun t => (r.val _).app (t,Arrow.drop _),fun u t =>
      (r.val _).natural u (t,Arrow.drop _)⟩
  have d : Arrow.ident 0 = Arrow.drop 0 := Arrow.zero.symm
  have w : (arr T).cls (f.app ((p.val _).app v)) = (arr T).cls (f.app ((one D).app x)) :=
    congrArg f.components g
  have a : (arr T).quotient.app ((Marking.eval (B := globes (n+1)) (P := P) T (0 : Fin (n+1)) v).app
      ((restrictLabel p T).app r)) = (arr T).cls (f.app ((p.val _).app v)) := by
    refine ((arr T).quotient_zero _).trans ?_
    refine (congrArg (fun u => (arr T).cls ((r.val _).app (m := 0)
      ((p.val _).app ((P.obj _).constant v 0),u))) d).trans ?_
    exact congrArg (fun t => (arr T).cls ((r.val _).app (m := 0) ((p.val _).app t,Arrow.drop 0)))
      ((P.obj _).constant_zero v)
  refine ⟨c,l.trans (a.trans (w.trans ?_))⟩
  symm
  refine ((arr T).quotient_zero _).trans ?_
  refine (congrArg (fun u => (arr T).cls ((r.val _).app (m := 0)
    ((arr D).constant ((one D).app x) 0,u))) d).trans ?_
  exact congrArg (fun t => (arr T).cls (f.app t)) ((arr D).constant_zero ((one D).app x))

theorem detects (k : CoversUnits A p)
    (r : ((restrict (outer (theta n)) D).maps (restrict (outer (theta n)) T)).obj m)
    (e : (A.valid T).has ((restrictLabel p T).app r)) :
    ((units D).valid T).has r := by
  let u : Arrow 0 m := Arrow.pick 0
  have v := (A.valid T).stable u e
  rw [← (restrictLabel p T).natural] at v
  exact (units D).components ((Simp.quotient _).natural u r) (detects_zero A p k _ v)

end

end Row
end Positive
end WeakUnits.Theta
