module
public import WeakUnits.ObstructionDegrees
public import WeakUnits.PullbackLoops

@[expose] public section

/-! # Components of nerve maps and homotopies between coherent cones -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n m : Nat}

namespace Diagram.Base
open Pasting.Fillers
variable {X Y Z : Simp} {P : Diagram J}

def asMap (d : (diagrams J Z).obj 0) : Map (nerve J) Z :=
  ⟨fun p => d.val p (Arrow.drop _),fun u p => (d.natural u p (Arrow.drop _)).symm⟩

def asCone (f : Map (nerve J) Z) : (diagrams J Z).obj 0 :=
  ⟨fun p _ => f.app p,fun u p _ => (f.natural u p).symm⟩

theorem drop_eq (u : Arrow n 0) : u = Arrow.drop n := by
  apply Arrow.ext
  intro i h
  have := u.bound i h
  change u.atV i h = 0
  omega

theorem asCone_map (d : (diagrams J Z).obj 0) : asCone (asMap d) = d :=
  Cone.ext fun p u => congrArg (read p · d) (drop_eq u).symm

theorem cone_path {f g : Map (nerve J) Z} (h : Homotopic f g) :
    (diagrams J Z).cls (asCone f) = (diagrams J Z).cls (asCone g) := by
  induction h with
  | step h =>
    let t : (diagrams J Z).obj 1 :=
      ⟨fun p u => h.run p u,fun u p t => (h.natural u p t).symm⟩
    exact Quotient.sound (Components.Path.step (G := (diagrams J Z).edges)
      ⟨t,Cone.ext fun p u => h.start p,Cone.ext fun p u => h.finish p⟩)
  | symm _ e => exact e.symm
  | trans _ _ e h => exact e.trans h

theorem map_path {s t : (diagrams J Z).obj 0} (h : (diagrams J Z).cls s = (diagrams J Z).cls t) :
    Homotopic (asMap s) (asMap t) := by
  have w : Components.Path (diagrams J Z).edges s t := Quotient.exact h
  clear h
  induction w with
  | step e =>
    obtain ⟨d,rfl,rfl⟩ := e
    exact .step ⟨fun p u => d.val p u,fun u p v => (d.natural u p v).symm,fun _ => rfl,fun _ => rfl⟩
  | rev _ e => exact e.symm
  | concat _ _ e h => exact e.trans h

theorem null_iff (d : (diagrams J Z).obj 0) :
    Null d ↔ ∃ y : Z.obj 0, Homotopic (asMap d) ((terminate _).thenMap (basepoint y)) := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y,map_path h⟩
  rintro ⟨y,h⟩
  have e := cone_path h
  rw [asCone_map,show (terminate _).thenMap (basepoint y) = asMap ((uniform J Z).app y) from rfl,
    asCone_map] at e
  exact ⟨y,e⟩

theorem nerve_edge (f : J.Hom a b) :
    (nerve J).cls (String.const a 0) = (nerve J).cls (String.const b 0) :=
  Homotopic.vertices (.step ((fixedBase J (nerve J)).transfer f))
    (asCone (identity (nerve J)))

theorem nerve_route (q : Obstruction.Route J.Hom a b) :
    (nerve J).cls (String.const a 0) = (nerve J).cls (String.const b 0) := by
  induction q with
  | start => rfl
  | next _ f e => exact e.trans (nerve_edge f)
  | prev _ f e => exact e.trans (nerve_edge f).symm

theorem nerve_connected (h : Obstruction.Connected J.Hom a) (s t : (nerve J).obj 0) :
    (nerve J).cls s = (nerve J).cls t := by
  have all (p : (nerve J).obj 0) : (nerve J).cls (String.const a 0) = (nerve J).cls p := by
    have e := start_equal (n := 0) (J := J) p
    rw [Arrow.zero] at e
    exact (nerve_route (Classical.choice (h p.first))).trans (congrArg _ e.symm)
  exact (all s).symm.trans (all t)
end Diagram.Base
end WeakUnits.Bar
