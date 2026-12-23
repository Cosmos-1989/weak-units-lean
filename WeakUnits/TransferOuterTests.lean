module
public import WeakUnits.InnerStrings
public import WeakUnits.DetectAllAxes

@[expose] public section

/-! # Evaluation at an inner index and transport of the outer tests -/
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


namespace InnerIndex
open Ran
variable {Y Z : Pre (delta D)} {B E : Pre (delta C)}
variable (F : Index V W)

open Pasting (StringDiagram)
variable (p : Transform (descend F B) Y)

def fixIndex (t : C.Obj) : Fun (delta base) (delta C) where
  obj s := (s.1,t)
  map f := (f.1,C.unit t)
  ident _ := rfl
  comp _ _ := Prod.ext rfl (C.left _).symm

abbrev atIndex (B : Pre (delta C)) (t : C.Obj) := B.pull (fixIndex t)

def atMap (s : D.Obj) : Transform (atIndex B (F.obj s)) (atIndex Y s) where
  val i := p.val (i.1,s)
  natural := by
    intro i j n f z
    refine Eq.trans ?_ (p.natural (x := (i.1,s)) (y := (j.1,s)) (f.1,D.unit s) z)
    apply congrArg (p.val (i.1,s)).app
    exact congrArg (fun g => (B.act (x := (i.1,F.obj s)) (y := (j.1,F.obj s)) g).app z)
      (Prod.ext rfl (F.ident s).symm)

theorem axis_at (B : Pre (delta C)) :
    AxisComplete B ↔ AxisComplete (atIndex B C.pt) :=
  ⟨fun h => ⟨h.test,h.contains⟩,fun h => ⟨h.test,h.contains⟩⟩

variable (w : ∀ x, HEquiv (p.val x))
include w

theorem axis_iff (e : F.obj D.pt = C.pt) : AxisComplete B ↔ AxisComplete Y := by
  have v := axis_transport (atMap F p D.pt) (fun _ => w _)
  have r := congrArg (fun x => AxisComplete (atIndex B x)) e
  exact (axis_at B).trans ((iff_of_eq r.symm).trans (v.trans (axis_at Y).symm))

theorem segal (k : InjectiveFibrant B) (l : InjectiveFibrant Y) (d : Segal (rows B)) :
    Segal (rows Y) := by
  have b : Fibrant (rows B) := (forms C).restrict_fibrant k
  have c : Fibrant (rows Y) := (forms D).restrict_fibrant l
  intro a s
  let u := arrow (lattice base) (atMap F p s)
  have h := (between u a ()).equiv (Probes.object_kan b (0,F.obj s))
    (Probes.object_kan c (0,s)) (fun _ => Fixed.vread_kan b _ (0 : Fin 2))
    (fun _ => Fixed.vread_kan c _ (0 : Fin 2)) (w _) (fun _ => w _)
  have g := (d a (F.obj s)).comp h
  exact HEquiv.cancel_left (w (a,s)) ((congrArg HEquiv (compare_read u a ())).mp g)

end InnerIndex

end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
