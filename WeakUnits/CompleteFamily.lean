module
public import WeakUnits.CompositionSquare
public import WeakUnits.ClassRecognition

@[expose] public section

/-! # Complete targets relative to the boundary of the previously fixed cell -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

structure CompleteFamily {T : Pre (theta n)} (B : Boundary (restrict (site n) T) Z) : Prop where
  lift : B.LiftsOver
  good : B.Good (Support.thetaSystem n)
  complete : Total n T B

theorem CompleteSegal.family {T : Pre (theta n)} (k : CompleteSegal T) :
    CompleteFamily (closed (site n) T) :=
  ⟨over_closed k.fibrant.injective _,good k.fibrant _,k.complete⟩

namespace CompleteFamily
variable {T : Pre (theta (n+1))} {B : Boundary (restrict (site (n+1)) T) Z}
    (k : CompleteFamily B)

theorem next (k : CompleteFamily B) :
    CompleteFamily (n := n) (T := under T) (suspended (W := site n) B) :=
  ⟨LiftsOver.next k.lift k.good,k.good.next,k.complete.next⟩

theorem hom (k : CompleteFamily B) {a b : (ob T).obj 0}
    (h : (domBase B).app a = (domBase B).app b) :
    CompleteSegal (n := n) (Action.hom T a b) :=
  ⟨Action.hom_segal k.lift k.good h,Action.hom_complete k.complete k.good h⟩

end CompleteFamily

open Cells
namespace Comparison
variable {B : Type} {d directions : Nat} {S : Signature B d directions} {U : Layer S}
  {L : Layer U.next} {i : Fin directions} {hi : i.val = d} {R : Parallel L} {a : B} {x y z : U.X a}
  (M : Comparison A L i hi)

theorem same_base (p q : Cells.Hom L x y) :
    (A.suspended.proj C.pt).app (M.label p) = (A.suspended.proj C.pt).app (M.label q) :=
  Boundary.Pair.ext ((M.source p).trans (M.source q).symm) ((M.target p).trans (M.target q).symm)

end Comparison
end
end Outer

end Positive
end WeakUnits.Theta
