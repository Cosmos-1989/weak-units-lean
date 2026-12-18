module
public import WeakUnits.UnitAdjunction

@[expose] public section

/-! # Full faithfulness from the marked cones on representables -/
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

open Ran (derived writeMap adjunction forward backward)
variable {r : (mapsFrom W X T).obj n}

variable (W : Wide C) (B : Collapses C) (X T : Pre C)

theorem strict (p : (X.maps T).obj n) :
    ((marks W B X).valid T).has ((restriction W X T).app p) := by
  rintro i _ ⟨v,rfl⟩
  let u := Arrow.ident n
  have e := (p.natural (B.arrow i) (n := n) ((X.obj _).constant v n,u))
  exact (congrArg (T.act (B.arrow i)).saturation.has
    ((congrArg (fun z => (p.val (B.upper i)).app (m := n) (z,u))
       ((X.act (B.arrow i)).natural (Arrow.drop n) v)).symm.trans e)).mpr ((T.act _).sat _)

def restrictMarked : Map (X.maps T) ((marks W B X).valid T).toSimp :=
  ⟨fun p => ⟨_,strict W B X T p⟩,fun _ _ => rfl⟩

def viaEnd : Map ((marks W B X).valid T).toSimp ((marks W B X).coherent T).toSimp :=
  Pasting.ComponentsOf.cut (Ran.asDerived (restrict W X) (restrict W T))
    (fun e => ((marks W B X).strict_iff T _).mpr e)

variable {W T}

theorem via_equiv (l : Fibrant (restrict W T)) (k : ∀ x, KanObject (T.obj x)) :
    HEquiv (viaEnd W B X T) :=
  let A := marks W B X
  Pasting.ComponentsOf.equiv (Ran.inclusion _ l k)
    (fun e => A.components e) (A.coherent_closed T) (fun f => A.strict_iff T f)

theorem comparison :
    (restrictMarked W B X T).thenMap (viaEnd W B X T) =
      ((unrestricted X T).to.thenMap ((unit W B T).out (whole X))).thenMap
        (adjoint W B X T).to := by
  apply Pasting.Map.ext
  intro n p
  exact Subtype.ext (congrArg (fun f => Pasting.Map.app f ((unrestricted X T).to.app p))
    (Ran.factors (embed W) (whole X) (whole T)).symm)

theorem restriction_equiv (k : InjectiveFibrant T) (l : Fibrant (restrict W T))
    (h : ∀ x, HEquiv (cone W B T x)) : HEquiv (restrictMarked W B X T) := by
  have a : ∀ x, KanObject (T.obj x) := object_kan k
  apply HEquiv.cancel_right (via_equiv B X l a)
  rw [comparison]
  exact ((HEquiv.of_iso _).comp
    (Mor.out_equiv ((weak_iff _ _ _).mpr h) (Entire.injective k) (fibrant _ _ a) _)).comp
      (.of_iso _)

end
end Unital

end Positive
end WeakUnits.Theta
