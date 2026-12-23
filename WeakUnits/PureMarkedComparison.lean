module
public import WeakUnits.PureMarkedMapping
public import WeakUnits.CompletedRealization

@[expose] public section

/-! # Factorization of the marked derived mapping equivalence through the pure site -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace PureSite
noncomputable section
open Rect Disks
open Pasting (HEquiv KanObject)
open Pasting.ComponentsOf (Closed cut)
variable {P : Space (site n)} (A : Marking (globes n) P) (T : Pre (theta n))

def compare : Map (A.valid T).toSimp (marked A T).toSimp :=
  (includeStrict A T).thenMap (down A T)

theorem square (P : Space (site n)) (T : Pre (theta n)) :
    ((Ran.asDerived P (restrict (site n) T)).thenMap
      (Ran.res (incl n) P (restrict (site n) T))).thenMap (rows P T) =
      Ran.coherent (rho n) P (restrict (site n) T) := by
  let g := Ran.asDerived P (restrict (site n) T)
  have z := Ran.res_comp (incl n) (rectangles n) P (restrict (site n) T)
  exact (congrArg (Pasting.Map.thenMap g) z).trans (Ran.after_inclusion (rho n) P _)

theorem factor : (compare A T).thenMap (markedRows A T) = Disks.comparison A T :=
  Pasting.Map.ext fun p => Subtype.ext (congrArg (fun f => Pasting.Map.app f p.val) (square P T))

theorem equivalence (k : SegalFibrant (Support.thetaSystem n) T) :
    HEquiv (compare A T) :=
  HEquiv.cancel_right (markedRows_equiv A T k) (by rw [factor]; exact marked_rect A T k)

def pureProject : Map ((Realization.realize A).maps T) (marked A T).toSimp :=
  (Realization.project A T).thenMap (compare A T)

theorem pure_mapping (k : Outer.CompleteSegal T) :
    HEquiv (pureProject A T) ∧ HEquiv (markedRows A T) ∧
    (pureProject A T).thenMap (markedRows A T) =
      (Realization.project A T).thenMap (Disks.comparison A T) := by
  refine ⟨(Pasting.HEquiv.of_trivial (Realization.lifting _ k)).comp (equivalence A T k.fibrant),
    markedRows_equiv A T k.fibrant,?_⟩
  exact congrArg (Pasting.Map.thenMap (Realization.project A T)) (factor A T)

end
end PureSite
end Positive
end WeakUnits.Theta
