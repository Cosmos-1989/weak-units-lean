module
public import WeakUnits.NerveComponents

@[expose] public section

/-! # A loop test in the simplicial path fibration of a one-type -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n m : Nat}

namespace Diagram.Base
open Pasting.Fillers
variable {X Y Z : Simp} {P : Diagram J}

open Arc (fibre)

def stationary (z : Z.obj 0) : (head z).obj 0 :=
  (MappingPath.sectionMap (basepoint z)).app ()

theorem stationary_end (z : Z.obj 0) : (finish z).app (stationary z) = z :=
  (Z.ident _).trans (Z.constant_zero _)

def resting (f : Map X Z) (x : X.obj 0) : (obstruction f (f.app x)).obj 0 :=
  ⟨stationary (f.app x),x,stationary_end _⟩

/-- A path in the pullback starting at the stationary path projects to
    an edge zigzag in X. If it returns over x, its final path is a loop in Z.
    Triviality means that loop is in the stationary component relative to both ends. -/
def NullLoops (f : Map X Z) (x : X.obj 0) :=
  FixedByLoops (Fork.last (finish (f.app x)) f) (resting f x)

theorem tracks_section {f : Map X Z} {z : Z.obj 0}
    (s : Map X (obstruction f z)) (e : s.thenMap (Fork.last _ _) = identity X) :
    Homotopic ((terminate X).thenMap (basepoint z)) f := by
  let a := s.thenMap (Fork.first _ _)
  refine .step ⟨fun t u => (a.app t).line.app (u,Arrow.ident _),?_,fun t => (a.app t).eq.symm,?_⟩
  · intro i j u t v
    exact (congrArg (fun r : (head z).obj i => r.line.app (m := i) (u.comp v,Arrow.ident _))
      (a.natural u t)).trans ((a.app t).line.natural u (v,Arrow.ident _))
  intro n t
  exact (s.app t).meet.trans (congrArg f.app (congrArg (fun q : Map X X => q.app t) e))

theorem loop_test (h : Obstruction.Connected J.Hom a) (k : KanObject Z) (z : OneType Z)
    (t : (diagrams J Z).obj 0) (x : (nerve J).obj 0) :
    Null t ↔ NullLoops (asMap t) x := by
  let f := asMap t
  let y := f.app x
  let p := Fork.last (finish y) f
  let u := resting f x
  have b : KanFibration (finish y) := finish_kan k y
  have r : KanFibration p := MappingPath.right_kan b
  constructor
  · intro v
    obtain ⟨w,m⟩ := (null_iff t).mp v
    exact TrivialAction.fixed ((action_iff b m).mpr (constant_action _ w)) u
  intro v
  have d : Truncated (fibre p (p.app u)).toSimp :=
    Truncated.pull (Over.kan p r x) (MappingPath.first_equiv x) (z y y)
  obtain ⟨s,e⟩ := TrivialFibration.lift_map
    (FixedByLoops.trivial v r (nerve_connected h x) d) (identity _)
  exact (null_iff t).mpr ⟨y,(tracks_section (s.thenMap (component u).incl) e).symm⟩

theorem loop_criterion (A : Base P Z) (d : ∀ j, Acyclic (P.obj j))
    (k : KanObject Z) (l : ∀ j, KanFibration (A.proj j))
    (h : Obstruction.Connected J.Hom a) (z : OneType Z) (s : P.limit.obj 0)
    (x : (nerve J).obj 0) :
    Acyclic A.limit.space ↔ NullLoops (asMap (A.projMap.onLimit.app s)) x :=
  (A.criterion d k l h z s).trans (loop_test h k z _ x)
end Diagram.Base
end WeakUnits.Bar
