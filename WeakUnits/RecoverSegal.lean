module
public import WeakUnits.FullCounit
public import WeakUnits.InnerRows
public import WeakUnits.ReflectCores
public import WeakUnits.ReflectCompleteness

@[expose] public section

/-! # Segal conditions of the full right extension from its first row -/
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

open Unital.Extension.Pin (unital_spine)
variable {Y Z : Pre (delta C)}

open Boundary (under closed good tests)
open Outer (CompleteSegal)
open Pasting (Sub PartialMap)
variable {Y Z : Pre (delta (theta n))}

abbrev bead (Y : Pre (delta C)) := rowAt (rows Y) 1

def readBead (Y : Pre (delta C)) :
    Transform (under (recover Y)) (bead Y) :=
  rowMap (arrow (lattice C) (εfull Y)) 1

variable (k : Regular Y) (g : CompleteSegal (bead Y))
include k g

theorem Regular.core (R : Shape (theta n)) {U V : Sub K} (i : Pasting.Below U V) :
    Boundary.Fills (closed (site (n+1)) (recover Y)) ((Support.thetaSystem (n+1)).core R) i := by
  let L := Support.thetaSystem n
  have d := tests k.extended L.wreathSystem (site n).step
  change Boundary.Fills _ (L.wreathSystem.core R) i
  erw [← cover_core L R]
  exact Boundary.Core.covered (k.spinal L (site n) R)
    (fun j => Boundary.Core.reflect (n := n) (X := under (recover Y)) (Y := bead Y)
      d.next (d.ends_kan (Pasting.discrete_kan _)) (good g.fibrant (site n))
      (Pasting.discrete_kan _) (readBead Y) (fun t => k.counit (1,t)) (R.slot j))

theorem Regular.segal_fibrant : SegalFibrant (Support.thetaSystem (n+1)) (recover Y) := by
  refine ⟨k.extended,fun x => (exact_mapping _).mp ⟨top _,?_⟩⟩
  intro K U V i p q e
  let b : PartialMap V (Pasting.discrete Unit) := ⟨fun _ _ => (),fun _ _ _ => rfl⟩
  have r : p.post (Site.test (recover Y) i) = sections (power (recover Y) U) ((Support.thetaSystem (n+1)).core x) q.point :=
    e.trans (congrArg (fun y => Label.restr y (top _)) q.full_label.symm)
  obtain ⟨t,u,_,v⟩ := k.core g x i q.point p b (PartialMap.ext fun _ _ => rfl)
    (fun _ _ => PartialMap.ext fun _ _ => rfl) r
  exact ⟨(yoneda (power (recover Y) V) t).label,v,Label.ext fun h _ =>
    (congrArg ((power (recover Y) U).res h) u).trans (q.repr h)⟩

theorem Regular.inner_complete : Unital.Change.InnerComplete (recover Y) :=
  g.complete.reflect (good (k.segal_fibrant g) (site (n+1))).next
    (good g.fibrant (site n)) (readBead Y) (fun t => k.counit (1,t))


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
