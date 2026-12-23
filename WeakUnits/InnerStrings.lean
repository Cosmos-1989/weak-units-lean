module
public import WeakUnits.InnerLimits

@[expose] public section

/-! # Right Kan extension in the inner directions preserves the outer Segal maps -/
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

open Ran.Strict (address probe)
variable (Y : Pre (delta D)) (a : Nat)

open Pasting (StringDiagram)
open Bar (Diagram)
open Unital.Extension.Pin (unitStep)

variable (x : C.Obj)

abbrev src := direction F Y 1 (Arrow.pick (0 : Fin 2)) x
abbrev dst := direction F Y 1 (Arrow.pick (1 : Fin 2)) x

def strand : Diagram.NatMap (diagram F Y a x)
    (Diagram.Strings.rows (src F Y x) (dst F Y x) a) where
  val t := read (rows Y) a t.src
  natural := by
    intro s t n f z
    refine StringDiagram.Entry.ext (fun i => ?_) (fun j => ?_)
    · exact (move Y (Arrow.pick i)).natural f.leg z
    exact (move Y (unitStep j).val).natural f.leg z

def descendGraph :
    StringDiagram.Hom (graph (rows (rise F Y)) a x)
      (Diagram.Strings.graph (src F Y x) (dst F Y x) a) where
  base := (limitMap F Y 0).val x
  arrow _ := (limitMap F Y 1).val x
  left _ z := congrArg (fun f => Map.app f z) (limit_natural F Y 1 (Arrow.pick (0 : Fin 2)) x)
  right _ z := congrArg (fun f => Map.app f z) (limit_natural F Y 1 (Arrow.pick (1 : Fin 2)) x)

theorem strand_square :
    (read (rows (rise F Y)) a x).thenMap (descendGraph F Y a x).map =
      (((limitMap F Y a).val x).thenMap (strand F Y a x).onLimit).thenMap
        (Diagram.Strings.iso (src F Y x) (dst F Y x) a).to := by
  apply Map.ext
  intro m z
  exact StringDiagram.Entry.ext
    (fun i => congrArg (fun f => Map.app f z) (limit_natural F Y a (Arrow.pick i) x).symm)
    (fun j => congrArg (fun f => Map.app f z) (limit_natural F Y a (unitStep j).val x).symm)

variable {Y}
theorem rise_fibrant (k : InjectiveFibrant Y) :
    Fibrant (rows (rise F Y)) :=
  (forms C).restrict_fibrant ((along F).right_fibrant k)

theorem rise_spines (k : InjectiveFibrant Y) (s : Segal (rows Y)) :
    Segal (rows (rise F Y)) := by
  have h : Fibrant (rows Y) := (forms D).restrict_fibrant k
  intro a x
  have w := (strand F Y a x).equiv (fun t => object_kan k (a,t.src))
    (fun t => StringDiagram.kan (Probes.object_kan h (0,t.src))
      (fun _ => Fixed.vread_kan h t.src (0 : Fin 2))) (fun t => s a t.src)
  have j := (descendGraph F Y a x).equiv (Probes.object_kan (rise_fibrant F k) (0,x))
    (Diagram.limit_kan (P := diagram F Y 0 x) (fun t => object_kan k (0,t.src)))
    (fun _ => Fixed.vread_kan (rise_fibrant F k) x (0 : Fin 2))
    (fun _ => (src F Y x).kan (fun t => Fixed.vread_kan h t.src (0 : Fin 2)))
    (limit_equiv F Y 0 k x) (fun _ => limit_equiv F Y 1 k x)
  apply HEquiv.cancel_right j
  rw [strand_square]
  exact ((limit_equiv F Y a k x).comp w).comp (.of_iso (Diagram.Strings.iso _ _ _))

end InnerIndex

end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
