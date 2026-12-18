module
public import WeakUnits.DiscreteReplacement
public import WeakUnits.RowCounit

@[expose] public section

/-! # Rectangular replacement fixes discrete objects compatibly with their parameters -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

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

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

open Unital.Extension (fromPoint)
open Unital.Extension.Pin (unitStep)
open Pasting (StringDiagram)

open Pasting (discrete)
variable {I : Type} (B : Objects R (discrete I))

def below (t : C.Obj) (u : (Ran.OverId (lattice C) (0,t)).Obj) :
    SimpIso (R.obj u.src) (discrete I) := by
  rcases u with ⟨⟨a,s⟩,f,h⟩
  obtain rfl : a = 0 := Nat.eq_zero_of_le_zero (Runs.size h.1)
  exact B.iso s

def fixedZero (t : C.Obj) : SimpIso ((Ran.replace R).obj (0,t)) (R.obj (0,t)) :=
  Ran.discreteAt R (0,t) I (below B t)

def replacedObjects : Objects (Ran.replace R) (discrete I) where
  iso t := (fixedZero B t).seq (B.iso t)
  comm := by
    intro s t n f z
    let w := (fixedZero B t).to.app z
    have d : ((Ran.eta R).val (0,t)).app w = z := (fixedZero B t).left z
    let u : (lattice C).has (x := (0,s)) (y := (0,t)) (Arrow.ident 0,f) :=
      ⟨Increasing.ident _,trivial⟩
    have r := ((Ran.eta R).natural (x := (0,s)) (y := (0,t)) (Arrow.ident 0,f) u w).trans
      (congrArg ((Ran.replace R).act _ u).app d)
    exact (congrArg (fun x => (B.iso s).to.app ((fixedZero B s).to.app x)) r.symm).trans
      ((congrArg (B.iso s).to.app ((fixedZero B s).right _)).trans (B.comm f w))

include B in
theorem to_object {X : Simp} (k : KanObject X) (t : C.Obj) (a : Map X (R.obj (0,t))) :
    KanFibration a := by
  apply KanFibration.remove (B.iso t).to (B.iso t).one
  intro Y U V i e
  exact KanObject.to_discrete k _ i e

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
