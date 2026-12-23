module
public import WeakUnits.PureMapping

@[expose] public section

/-! # Restriction of the intrinsic pure markings to rectangular globes -/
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

abbrev space (P : Space (site n)) (T : Pre (theta n)) :=
  Ran.derived (P.pull (incl n)) ((restrict (site n) T).pull (incl n))

def rows (P : Space (site n)) (T : Pre (theta n)) :
    Map (space P T) (Ran.derived (P.pull (rho n)) ((restrict (site n) T).pull (rho n))) :=
  Ran.res (rectangles n) (P.pull (incl n)) ((restrict (site n) T).pull (incl n))

def atShape (r : (space P T).obj m) (i : Fin n) (d : Directed (theta n)) : Prop :=
  ∀ h : Pure n d.high, ∀ v, atDisk A i d v →
    (T.act d.down).saturation.has
      ((Ran.evaluate (P.pull (incl n)) ((restrict (site n) T).pull (incl n)) ⟨d.high,h⟩ v).app r)

theorem detect_rows (r : (space P T).obj m) :
    (rectDerived A T).has ((rows P T).app r) ↔ (marked A T).has r := by
  apply forall_congr'
  intro i
  have e : atShape A T r i ((disk n i).image (rho n).toFun) ↔ atShape A T r i (pair n i).dir :=
    iff_of_eq (congrArg (atShape A T r i) (rectangular n i))
  refine Iff.trans ?_ (e.trans ?_)
  · constructor
    · intro k _ v u
      exact (congrArg (T.act ((disk n i).image (rho n).toFun).down).saturation.has
        (Ran.evaluate_res (rectangles n) r (disk n i).high v)).mp (k v u)
    · intro k v u
      exact (congrArg (T.act ((disk n i).image (rho n).toFun).down).saturation.has
        (Ran.evaluate_res (rectangles n) r (disk n i).high v)).mpr (k (pure _ _) v u)
  constructor
  · exact fun k v u => k (pure_globe n _ (pair n i).isHigh) _ ⟨v,u,HEq.rfl⟩
  rintro k _ v ⟨w,u,e⟩
  obtain rfl := eq_of_heq e
  exact k _ u

def markedRows : Map (marked A T).toSimp (rectDerived A T).toSimp :=
  cut (rows P T) (fun u => (detect_rows A T _).mpr u)

theorem markedRows_equiv (h : SegalFibrant (Support.thetaSystem n) T) :
    HEquiv (markedRows A T) :=
  Pasting.ComponentsOf.equiv (f := rows P T) (T := rectDerived A T) (full_mapping _ h)
    ((marking A).coherent_closed (T.pull (incl n).toFun))
    ((rectMarks A).coherent_closed (T.pull (rho n).toFun)) (detect_rows A T)

end
end PureSite
end Positive
end WeakUnits.Theta
