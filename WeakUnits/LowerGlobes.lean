module
public import WeakUnits.GlobeLayers
public import WeakUnits.CoreReduction

@[expose] public section

/-! # Truncation on the lower globes of a four-dimensional target -/
namespace WeakUnits.Theta.Positive.Outer
open Site Strings Collapse.Wreath Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Pasting.Arc (fibre atEnd)
open Pasting.Fillers (Acyclic Level between)
open Action (atPair hom)
noncomputable section
variable {C : Cat} {n m d : Nat} {X : Pre (wreath C)}

namespace UnitPaths

open Rect.Multi (Top)
variable {z w : C.Obj}

namespace Globe

open Collapse (topGlobe)
def cutLast (X : Pre (theta (n+1))) := X.pull (Reduction.top n).i
abbrev three (X : Pre (theta 4)) := cutLast X
abbrev two (X : Pre (theta 4)) := cutLast (three X)
abbrev first (X : Pre (theta 4)) := cutLast (two X)

theorem segal {X : Pre (theta (n+1))} (k : SegalFibrant (Support.thetaSystem (n+1)) X) :
    SegalFibrant (Support.thetaSystem n) (cutLast X) :=
  ⟨(Reduction.top n).restrict_injective k.injective,
    fun x => (exact_mapping _).mp (Reduction.segal n k.locality x)⟩

def HasBound (r : Nat) (Y : Pre (theta (n+1))) :=
  ∀ t : (Y.obj (topGlobe (n+1)).obj).obj 0, Bounded r (fixed Y (topRim n).face t)

theorem face₁ (i : Bool) :
    (Reduction.top 3).i.map ((Reduction.top 2).i.map ((Reduction.top 1).i.map
      ((topRim 0).face i))) = (Disks.pair 4 0).faces.face i := by
  cases i <;> exact point_one rfl

theorem face₂ (i : Bool) :
    (Reduction.top 3).i.map ((Reduction.top 2).i.map ((topRim 1).face i)) =
      (Disks.pair 4 1).faces.face i := by
  change up ((Reduction.top 2).i.map ((Reduction.top 1).i.map ((topRim 0).face i))) =
    up ((Disks.pair 3 0).faces.face i)
  exact congrArg up (by cases i <;> exact point_one rfl)

def rise {a b : (theta n).Obj} (f : (theta n).hom a b) :
    (theta (n+1)).hom (susp a) (susp b) := up f

theorem face₃ (i : Bool) :
    (Reduction.top 3).i.map ((topRim 2).face i) = (Disks.pair 4 2).faces.face i := by
  change rise (rise ((Reduction.top 1).i.map ((topRim 0).face i))) =
    rise (rise ((Disks.pair 2 0).faces.face i))
  exact congrArg rise (congrArg rise (by cases i <;> exact point_one rfl))

theorem face₄ (i : Bool) : (topRim 3).face i = (Disks.pair 4 3).faces.face i := by
  change rise (rise (rise ((topRim 0).face i))) = rise (rise (rise ((Disks.pair 1 0).faces.face i)))
  exact congrArg rise (congrArg rise (congrArg rise (by cases i <;> exact point_one rfl)))

variable {T : Pre (theta 4)} (k : CompleteSegal T) (u : Top T)

include k u
theorem first_bound : HasBound 3 (first T) := by
  intro t
  have v := all k u 0 t
  rw [← funext face₁] at v
  exact v

theorem two_bound : HasBound 2 (two T) := by
  intro t
  have v := all k u 1 t
  rw [← funext face₂] at v
  exact v

theorem three_bound : HasBound 1 (three T) := by
  intro t
  have v := all k u 2 t
  rw [← funext face₃] at v
  exact v

theorem four_bound : HasBound 0 T := by
  intro t
  have v := all k u 3 t
  rw [← funext face₄] at v
  exact v

end Globe

end UnitPaths
end
end WeakUnits.Theta.Positive.Outer
