module
public import WeakUnits.InverseGenerators
public import WeakUnits.CompletedEquivalence

@[expose] public section

/-! # Forcing precisely the invertible vertices in a complete target -/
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

open SmallObject
open Entire.Generated (Presentation Request Hit)
open Transport (Four)
open Disks (pair globes)
namespace GlobeInverse
variable {T Y : Pre (theta n)} {R : Simp} {B : Boundary (restrict (site n) T) Z}

theorem of_component (g : B.Good (Support.thetaSystem n)) (i : Fin n) (x : Vertex T i)
    (h : (T.act (pair n i).down).saturation.has x) : Has n T B i x := by
  induction n generalizing Z with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact Invertible.of_saturated (A := B) (Good.spinal g _) (Good.endpoints g _) h
    | succ i => exact ih g.next i x h

theorem exact_marks (k : CompleteSegal T) (i : Fin n) (x : Vertex T i) :
    (marks T).has i x ↔ (T.act (pair n i).down).saturation.has x :=
  ⟨saturated k.complete i x,of_component (good k.fibrant _) i x⟩

def lift (f : Transform T Y) : Marks.Hom (marks T) (marks Y) :=
  ⟨f,fun i x => send (B := closed _ T) f (closed _ Y) i x⟩

theorem trivial (Y : Pre (theta n)) (k : CompleteSegal T) :
    TrivialFibration ((marks Y).inclusion.into T) := by
  intro K U V i p b e
  exact (marks Y).relative_extension
    (Disks.tests k.fibrant.injective k.complete.tests) i p b e (fun _ _ => all k.complete _)

theorem local_inclusion (T : Pre (theta n)) : Realization.Local (marks T).inclusion :=
  fun _ k => Pasting.HEquiv.of_trivial (trivial _ k)

end GlobeInverse
end
end Outer

end Positive
end WeakUnits.Theta
