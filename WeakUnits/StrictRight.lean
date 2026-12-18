module
public import WeakUnits.ProbeFibration
public import WeakUnits.DerivedStrictification

@[expose] public section

/-! # The ordinary enriched right extension on a wide site -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

namespace Strict
open Probes (idAt single)
open Pasting (SimpIso HEquiv KanObject KanFibration TrivialFibration)
variable (F : Index V W) (Y : Space V)

abbrev rep (W : Wide C) (x : C.Obj) := Probes.family W (fun _ : Unit => x)
abbrev gen (W : Wide C) (x : C.Obj) := idAt W (fun _ : Unit => x) ()
def post (f : C.hom x y) (h : W.has f) : Mor (rep W x) (rep W y) :=
  Probes.maps (fun _ => f) (fun _ => h)

abbrev probe (x : C.Obj) := (rep W x).pull F
abbrev address (x : C.Obj) (t : D.Obj) := Probes.Entry W (fun _ : Unit => x) (F.obj t)

def obj : Space W where
  obj x := (probe F x).maps Y
  act f h := ((post f h).pull F).into Y
  ident := by
    intro x n r
    apply Mor.ext
    rintro d m ⟨⟨⟨⟩,g,l⟩,u⟩
    exact congrArg (fun a : address F x d => (r.val d).app (m := m) (a,u))
      (Sigma.ext rfl (heq_of_eq (Subtype.ext (C.right _))))
  comp := by
    intro x y z n f g h a r
    apply Mor.ext
    rintro d m ⟨⟨⟨⟩,b,l⟩,u⟩
    exact congrArg (fun q : address F z d => (r.val d).app (m := m) (q,u))
      (Sigma.ext rfl (heq_of_eq (Subtype.ext (C.assoc b f g))))

def counit : Mor ((obj F Y).pull F) Y where
  val t :=
    { app r := (r.val t).app (gen W (F.obj t),Arrow.ident _)
      natural u r := (r.val t).natural u (gen W (F.obj t),Arrow.ident _) }
  natural := by
    intro s t n f h r
    refine Eq.trans ?_ (r.natural f h (gen W (F.obj t),Arrow.ident n))
    exact congrArg (fun q : address F (F.obj t) s => (r.val s).app (m := n) (q,Arrow.ident n))
      (Sigma.ext rfl (heq_of_eq (Subtype.ext ((C.left _).trans (C.right _).symm))))

end Strict

end Ran
end Positive
end WeakUnits.Theta
