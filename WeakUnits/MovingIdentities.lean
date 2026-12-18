module
public import WeakUnits.MovingEdges

@[expose] public section

/-! # Paths to degenerate edges with a prescribed moving source -/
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

def Marked (T : Pre (wreath C)) (x : C.Obj) (e : Map K (T.obj (susp x))) :=
  ∀ {n} (t : K.obj n), (idle T x).saturation.has (e.app t)

def Idle (T : Pre (wreath C)) (x : C.Obj) (e : Map K (T.obj (susp x))) :=
  ∃ v : Map K (ob T), e = v.thenMap (idle T x)

theorem Idle.equal {e : Map K (T.obj (susp x))} (h : Idle T x e) :
    alongL (T := T) (x := x) e = alongR (T := T) (x := x) e := by
  obtain ⟨v,rfl⟩ := h
  exact (atLeft _ _).trans (atRight _ _).symm

theorem move_marked (k : Adequate T) (e : Map K (T.obj (susp x))) (u : Map (slab K) (ob T))
    (l : (plug K 0).thenMap u = alongL (T := T) (x := x) e)
    (v : x = C.pt) (h : Marked T x e) :
    ∃ s : Map (slab K) (T.obj (susp x)), (plug K 0).thenMap s = e ∧
      alongL (T := T) (x := x) s = u ∧ Idle T x ((plug K 1).thenMap s) := by
  subst x
  let a : Map K (one T).saturation.toSimp :=
    ⟨fun t => ⟨e.app t,h t⟩,fun f t => Subtype.ext (e.natural f t)⟩
  let b := ((plug K 1).thenMap u).thenMap (Pasting.Degeneracy.inject (one T))
  obtain ⟨s,l,r,g⟩ := Pasting.Track.both k.trivial a b u l.symm
    (Pasting.Map.ext fun _ => Outer.dom_one _)
  exact ⟨s.thenMap (one T).saturation.incl,
    congrArg (fun f => f.thenMap (one T).saturation.incl) l,g, (plug K 1).thenMap u,
    congrArg (fun f => f.thenMap (one T).saturation.incl) r⟩

structure Shift (T : Pre (wreath C)) (x : C.Obj) (e : Map K (T.obj (susp x)))
    (u : Map (slab K) (ob T)) (z : Prop) where
  path : Map (slab K) (T.obj (susp x))
  first : (plug K 0).thenMap path = e
  source : alongL (T := T) (x := x) path = u
  last : z → Idle T x ((plug K 1).thenMap path)

def shift (k : Adequate T) (x : C.Obj) (e : Map K (T.obj (susp x))) (u : Map (slab K) (ob T))
    (l : (plug K 0).thenMap u = alongL (T := T) (x := x) e)
    (z : Prop) (m : z → x = C.pt ∧ Marked T x e) : Shift T x e u z := by
  apply Classical.choice
  by_cases t : z
  · obtain ⟨s,a,b,c⟩ := move_marked k e u l (m t).1 (m t).2
    exact ⟨⟨s,a,b,fun _ => c⟩⟩
  obtain ⟨s,a,b⟩ := move_edge k e u l
  exact ⟨⟨s,a,b,fun v => (t v).elim⟩⟩

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
