module
public import WeakUnits.SlabFaces
public import WeakUnits.RepetitionCriterion
public import WeakUnits.CompleteHoms
public import WeakUnits.SplitRepresentables

@[expose] public section

/-! # Transporting a family of edges along a path of initial vertices -/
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

namespace Repetition

open Ordinal (size old fresh down)
variable {a b c : Term S}

variable {T X : Pre (wreath C)}

open Pasting.Track (slab plug stationary)
open Outer (ob arr one dom cod)

abbrev ground (T : Pre (wreath C)) := Boundary.closed (outer C) T

structure Adequate (T : Pre (wreath C)) : Prop where
  endFib : ∀ x, KanFibration ((ground T).endpoint x)
  trivial : TrivialFibration (Pasting.Degeneracy.project (one T) (dom T))
  spinal : ∀ S, (ground T).Spinal S

theorem adequate {Y : Pre (theta (n+1))} (k : Outer.CompleteSegal Y) :
    Adequate (C := theta n) Y := by
  have g := Boundary.good k.fibrant (outer (theta n))
  have z : KanFibration (dom (C := theta n) Y) :=
    Entire.Saturation.fibration ((wreath (theta n)).last _) (Strings.source (theta n).pt) Y
      (((wreath (theta n)).unique _).trans ((wreath (theta n)).unique _).symm)
      k.fibrant.injective
  exact ⟨g.endpoints,(Pasting.Degeneracy.test_iff Outer.dom_one z).mp
    (k.complete.tests ⟨0,Nat.zero_lt_succ _⟩),g.spinal⟩

abbrev alongL (e : Map K (T.obj (susp x))) := e.thenMap (T.act (Strings.source x))
abbrev alongR (e : Map K (T.obj (susp x))) := e.thenMap (T.act (Strings.target x))
abbrev idle (T : Pre (wreath C)) (x : C.Obj) := T.act ((wreath C).last (susp x))

theorem atLeft (u : Map K (ob T)) (x : C.Obj) :
    alongL (T := T) (x := x) (u.thenMap (idle T x)) = u :=
  Pasting.Map.ext fun t => idle_end (K := T.level _) (u.app t) (Strings.source x)

theorem atRight (u : Map K (ob T)) (x : C.Obj) :
    alongR (T := T) (x := x) (u.thenMap (idle T x)) = u :=
  Pasting.Map.ext fun t => idle_end (K := T.level _) (u.app t) (Strings.target x)

def endpoints (T : Pre (wreath C)) (u v : Map K (ob T)) : Map K (ground T).ends where
  app t := ⟨(),u.app t,v.app t,rfl,rfl⟩
  natural f t := Boundary.Pair.ext (u.natural f t) (v.natural f t)

theorem move_edge (k : Adequate T) (e : Map K (T.obj (susp x))) (u : Map (slab K) (ob T))
    (l : (plug K 0).thenMap u = alongL (T := T) (x := x) e) :
    ∃ s : Map (slab K) (T.obj (susp x)), (plug K 0).thenMap s = e ∧
      alongL (T := T) (x := x) s = u := by
  obtain ⟨s,v,w⟩ := Pasting.Track.move (k.endFib x) e
    (endpoints T u (stationary (alongR (T := T) (x := x) e)))
    (Pasting.Map.ext fun t => Boundary.Pair.ext (congrArg (fun f => Map.app f t) l.symm) rfl)
  exact ⟨s,v,Pasting.Map.ext fun t => congrArg Boundary.Pair.left
    (congrArg (fun f => Map.app f t) w)⟩

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
