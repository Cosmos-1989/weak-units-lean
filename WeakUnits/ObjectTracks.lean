module
public import WeakUnits.CechProjection
public import WeakUnits.PathPrefixes

@[expose] public section

/-! # The full vertex projection is a Kan fibration and lifts the path of object labels -/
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

open Pasting.Over.Fields (product Record)

def vertices (X : Pre (wreath C)) (S : Shape C) := ((ground X).points S).map

theorem vertices_kan {R : Support C} (h : SegalFibrant R.wreathSystem X) (S : Shape C) :
    KanFibration (vertices X S) := by
  let A := ground X
  have b := Boundary.good h (outer C)
  have k : KanFibration (product (A.adjacent S.len)
      (fun i => A.suspended.level (S.slot i))).proj :=
    Pasting.Over.Fields.kan _ fun _ => b.endpoints _
  intro K U V u
  exact Bar.Diagram.NatMap.kan_seq (Pasting.TrivialFibration.kan (b.spinal S)) k u

def map {q : Map V (ob X)} {r : Map W (ob X)} (p : Map V W) (e : p.thenMap r = q) :
    Transform (obj q) (obj r) where
  val _ :=
    { app := fun t => ⟨t.val,fun i j => p.app (t.tag i j),fun i j =>
        (congrArg (fun z => Map.app z (t.tag i j)) e).trans (t.atTag i j)⟩
      natural := fun u t => Labels.ext rfl fun i j => p.natural u (t.tag i j) }
  natural _ _ := rfl

def insert : Transform (obj q) (obj (last q)) := map (sectionMap q) (factored q)

abbrev Base (S : Shape C) := ((obj (last q)).obj S)

def paths (S : Shape C) : Map (slab (Base q S)) ((ground X).key S.len).space where
  app t := ⟨(),fun j =>
    (last q).app (shorten (f := q) (t.1.tag 0 j) t.2),fun _ => rfl⟩
  natural u t := Record.ext rfl fun i => (last q).natural u (shorten (f := q) (t.1.tag 0 i) t.2)

theorem paths_end (t : (Base q S).obj n) :
    (vertices X S).app t.val = (paths q S).app (t,const 1 n) :=
  Record.ext rfl fun i => by
    have w := congrArg (last q).app (shorten_end (f := q) (t.tag 0 i)).symm
    exact (t.atTag 0 i).symm.trans w

theorem paths_fixed (t : ((obj q).obj S).obj n) (u : Arrow n 1) :
    (paths q S).app (((insert q).val S).app t,u) = (vertices X S).app t.val :=
  Record.ext rfl fun i =>
    (congrArg (fun z => Map.app z (t.tag 0 i)) (factored q)).trans (t.atTag 0 i)

def anchored (q : Map V (ob X)) (S : Shape C) (a : Map (slab (Base q S)) (X.obj S)) :=
  (∀ {n} (x : (Base q S).obj n), a.app (x,const 1 n) = x.val) ∧
  (∀ {n} (x : ((obj q).obj S).obj n) t, a.app (((insert q).val S).app x,t) = x.val) ∧
  ∀ {n} (x : (Base q S).obj n) t, (vertices X S).app (a.app (x,t)) = (paths q S).app (x,t)

theorem lifting (k : KanFibration (vertices X S)) :
    ∃ a, anchored q S a := by
  obtain ⟨a,l,r,e⟩ := Pasting.Track.relative (U := ((insert q).val S).range)
    k ((forget (last q)).val S) (paths q S) 1 (paths_end q)
    (by rintro n _ ⟨t,rfl⟩; exact paths_fixed q t)
  exact ⟨a,l,fun x => r _ ⟨x,rfl⟩,e⟩

end Change

end
end Unital

end Positive
end WeakUnits.Theta
