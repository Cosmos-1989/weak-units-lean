module
public import WeakUnits.ObjectPullback

@[expose] public section

/-! # Changing objects along a map meeting every component induces a local equivalence -/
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

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

open Pasting.MappingPath (last shorten sectionMap factored shorten_start shorten_end)
open Repetition (ground)
open Pasting.Cylinder (const)
open Pasting.Track (slab plug)

open Pasting (discrete discrete_kan)
open Pasting.Arc (atEnd)
open Pasting.MappingPath (fibration)

theorem covers (a : KanObject V) (b : KanObject (ob X))
    (s : ∀ x : (ob X).obj 0, q.saturation.has x) :
    Function.Surjective (@(last q).app 0) := by
  intro x
  obtain ⟨y,w,z,l⟩ := Marks.path b (s x)
  obtain ⟨u,_,r⟩ := Pasting.Arc.lift (fibration q a b) w 1 ((sectionMap q).app y)
    ((congrArg (fun f => Map.app f y) (factored q)).trans l.symm)
  exact ⟨atEnd u 0,(Pasting.Arc.natural _ u _).trans ((congrArg (fun v => atEnd v 0) r).trans z)⟩

theorem comparison {R : Support C} (h : SegalFibrant R.wreathSystem X)
    (a : KanObject V) (s : ∀ x : (ob X).obj 0, q.saturation.has x)
    (k : Repetition.Adequate T) (t : InjectiveFibrant T) (v : Sweep.Receives T) :
    HEquiv ((forget q).into T) := by
  have b : KanObject (ob X) := object_kan h.injective _
  exact (descent (fibration q a b) (covers q a b s) k t v).comp (change_on_maps q h t)

theorem local_cover {Y : Pre (theta (n+1))} (h : SegalFibrant (Support.thetaSystem (n+1)) Y)
    (q : Map V (ob (C := theta n) Y)) (a : KanObject V)
    (s : ∀ x : (ob Y).obj 0, q.saturation.has x) :
    Realization.Local (n := n+1) (forget q) :=
  fun _ k => comparison q h a s (Repetition.adequate k) k.fibrant.injective (Sweep.receives k)

def chosen {I : Type} (f : I → (ob X).obj 0) : Map (discrete I) (ob X) :=
  ⟨fun i => (ob X).constant (f i) _,fun u i => ((ob X).constant_natural (f i) u).symm⟩

def all (X : Pre (wreath C)) := chosen (X := X) (fun i => i)

theorem all_local {Y : Pre (theta (n+1))} (h : SegalFibrant (Support.thetaSystem (n+1)) Y) :
    Realization.Local (n := n+1) (forget (all (C := theta n) Y)) := by
  apply local_cover h _ (discrete_kan _)
  intro x
  have e : (all Y).app (m := 0) x = x := (ob Y).constant_zero _
  exact (congrArg (all Y).saturation.has e).mp ((all Y).sat _)

end Change

end
end Unital

end Positive
end WeakUnits.Theta
