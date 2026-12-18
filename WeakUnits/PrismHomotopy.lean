module
public import WeakUnits.PrismCurrying

@[expose] public section

/-! # Maps joined by arbitrary vertex colours become homotopic in complete targets -/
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

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

open Outer (ob arr tri one dom cod)
variable {Y Z : Pre (wreath C)}

namespace Sweep
variable (r : Sweep X Y)

def maps (h : Receives T) : Map (Y.maps T) (X.maps (object T)) where
  app f := ((r.tensor _).post f).curry h
  natural _ _ := rfl

theorem side_eq (h : Receives T) (i : Fin 2) :
    (r.maps h).thenMap ((view T i).out X) = (r.side i).into T :=
  Pasting.Map.ext fun f => ((r.tensor _).post f).curry_end h i

theorem homotopic (k : Adequate T) (t : InjectiveFibrant T) (h : Receives T) :
    Homotopic ((r.side 0).into T) ((r.side 1).into T) :=
  (Homotopic.of_eq (r.side_eq h 0).symm).trans
    (((evaluations k t X).pre (r.maps h)).trans (.of_eq (r.side_eq h 1)))

theorem complete {Y : Pre (theta (n+1))} (h : Outer.CompleteSegal Y)
    {X Z : Pre (wreath (theta n))} (a : Sweep X Z) :
    Homotopic ((a.side 0).into Y) ((a.side 1).into Y) :=
  a.homotopic (Repetition.adequate h) h.fibrant.injective (receives h)

theorem local_of_section {X Y : Pre (wreath (theta n))} (p : Transform X Y)
    (s : Transform Y X) (u : s.thenMap p = Transform.id Y)
    (a : Sweep X X) (i : a.side 0 = p.thenMap s) (j : a.side 1 = Transform.id X) :
    Realization.Local (n := n+1) p := by
  intro T k
  refine ⟨s.into T,Homotopic.of_eq (congrArg (fun f => Transform.into f T) u),?_⟩
  have q := complete k a
  rw [i,j] at q
  exact q

end Sweep

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
