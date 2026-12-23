module
public import WeakUnits.PathCones
public import WeakUnits.LiftEdge

@[expose] public section

/-! # The obstruction to imposing a constant value on a coherent cone -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n m : Nat}

namespace Diagram.Base
open Pasting.Fillers
variable {X Y Z : Simp} {P : Diagram J}

variable (A : Base P Z) (d : ∀ j, Acyclic (P.obj j)) (k : KanObject Z)
    (l : ∀ j, KanFibration (A.proj j))

def Null (f : (diagrams J Z).obj 0) :=
  ∃ z : Z.obj 0, (diagrams J Z).cls f = (diagrams J Z).cls ((uniform J Z).app z)

theorem unique_component (q : Acyclic X) (s t : X.obj 0) : X.cls s = X.cls t :=
  HEquiv.one (.of_trivial (Acyclic.trivial q)) rfl

theorem solve {f : Map X Y} (h : KanFibration f) {x : X.obj 0} {y : Y.obj 0}
    (c : Y.cls (f.app x) = Y.cls y) : ∃ t, f.app t = y := by
  have e : Components.Path Y.edges (f.app x) y := Quotient.exact c
  have v : Arc.Rel (terminate Y) (f.app x) y := e.map id (by
    rintro _ _ ⟨u,rfl,rfl⟩
    exact ⟨u,rfl,rfl,(),rfl⟩)
  obtain ⟨t,_,r⟩ := Arc.lift_rel h v x rfl
  exact ⟨t,r⟩

include d l in
theorem obstruction_iff (s : P.limit.obj 0) :
    Nonempty (A.limit.space.obj 0) ↔ Null (A.projMap.onLimit.app s) := by
  constructor
  · rintro ⟨t⟩
    have u : A.projMap.onLimit.app t.cone = (uniform J Z).app t.value :=
      Cone.ext fun p v => t.constant p v
    exact ⟨t.value,(congrArg A.projMap.onLimit.components
      (unique_component (limit_acyclic d) s t.cone)).trans (congrArg _ u)⟩
  rintro ⟨z,h⟩
  obtain ⟨b,e⟩ := solve (A.projMap.kan l) h
  exact ⟨A.asPullback.inv.app ⟨b,z,e⟩⟩

include d k l in
theorem acyclic_if_uniform (e : HEquiv (uniform J Z)) : Acyclic A.limit.space := by
  let p := A.projMap.onLimit
  let u := uniform J Z
  have y : KanObject (diagrams J Z) := limit_kan (P := fixedBase J Z) (fun _ => k)
  have v : KanFibration p := A.projMap.kan l
  have h : HEquiv (Fork.first p u) :=
    MappingPath.by_fibres (Fork.last p u) p (g := u) (fun t => t.meet)
      (MappingPath.right_kan v) v k y e MappingPath.first_equiv
  obtain ⟨g,t,w⟩ := (HEquiv.of_iso A.asPullback).comp h
  intro L W
  exact Acyclic.transfer (limit_acyclic d) (KanFibration.domain (A.kan l) k)
    (show HEquiv g from ⟨_,w,t⟩) W

include d k l in
theorem acyclic_at (s : A.limit.space.obj 0)
    (e : ∀ y, HEquiv (uniform J (between s.value y))) : Acyclic A.limit.space := by
  have t : A.projMap.onLimit.app s.cone = (uniform J Z).app s.value :=
    Cone.ext fun p v => s.constant p v
  have h : Acyclic (obstruction (uniform J Z) (A.projMap.onLimit.app s.cone)) := by
    rw [t]
    intro L W
    exact Acyclic.pull (tracks_acyclic k s.value e) (coneObstruction J s.value).trivial W
  intro L W
  exact Acyclic.pull (resolution s.cone A.projMap.onLimit (limit_acyclic d)
    (A.projMap.kan l) h) A.asPullback.trivial W
end Diagram.Base
end WeakUnits.Bar
