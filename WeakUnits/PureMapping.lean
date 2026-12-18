module
public import WeakUnits.PureSite
public import WeakUnits.EndRestrictionLaws
public import WeakUnits.MarkedRectangles

@[expose] public section

/-! # The marked derived mapping space on the pure site -/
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

variable {P : Space (site n)} {T : Pre (theta n)}

theorem derived_pure (P : Space (site n)) (h : SegalFibrant (Support.thetaSystem n) T) :
    HEquiv (Ran.res (incl n) P (restrict (site n) T)) :=
  Ran.passes _ (rectangles n) _ _ (Ran.res_equiv _ _ (Ran.density n h) (object_kan h.injective))
    (full_mapping _ h)

def disks (n : Nat) : Collapses (cat n) :=
  ⟨Fin n,fun i => ⟨_,pure_globe n _ (pair n i).isHigh⟩,
    fun i => ⟨_,pure_globe n _ (pair n i).isLow⟩,fun i => (pair n i).down⟩

def marking (A : Marking (globes n) P) : Marking (disks n) (P.pull (incl n)) :=
  ⟨A.has⟩

def marked (A : Marking (globes n) P) (T : Pre (theta n)) :=
  (marking A).coherent (T.pull (incl n).toFun)

variable (A : Marking (globes n) P)

theorem detects (r : (Ran.derived P (restrict (site n) T)).obj m) :
    (marked A T).has ((Ran.res (incl n) _ _).app r) ↔ (A.coherent T).has r := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro v
  exact imp_congr_right fun _ => iff_of_eq
    (congrArg (T.act ((globes n).arrow i)).saturation.has
      (Ran.evaluate_res (incl n) r ((disks n).upper i) v))

def down (T : Pre (theta n)) : Map (A.coherent T).toSimp (marked A T).toSimp :=
  Pasting.ComponentsOf.cut (Ran.res (incl n) P (restrict (site n) T))
    (fun h => (detects A _).mpr h)

theorem down_equiv (h : SegalFibrant (Support.thetaSystem n) T) : HEquiv (down A T) :=
  Pasting.ComponentsOf.equiv (derived_pure P h) (A.coherent_closed _)
    ((marking A).coherent_closed (T.pull (incl n).toFun)) (detects A)

def includeStrict (T : Pre (theta n)) : Map (A.valid T).toSimp (A.coherent T).toSimp :=
  Pasting.ComponentsOf.cut (Ran.asDerived P (restrict (site n) T)) (fun k => (A.strict_iff T _).mpr k)

theorem include_equiv (h : SegalFibrant (Support.thetaSystem n) T) : HEquiv (includeStrict A T) :=
  Pasting.ComponentsOf.equiv
    (Ran.inclusion _ ((Forms.thetaForms n).restrict_fibrant h.injective) (object_kan h.injective))
    (fun s => A.components s) (A.coherent_closed _) (A.strict_iff T)

theorem marked_equiv (h : SegalFibrant (Support.thetaSystem n) T) :
    HEquiv ((includeStrict A T).thenMap (down A T)) :=
  (include_equiv A h).comp (down_equiv A h)

end
end PureSite

end Positive
end WeakUnits.Theta
