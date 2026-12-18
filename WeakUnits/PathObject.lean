module
public import WeakUnits.BoundaryLifting
public import WeakUnits.FunctionComplex
public import WeakUnits.PartialTrackLift

@[expose] public section

/-! # The endpoint map of a simplicial path object and relative path extension -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace PathObject
open Track

abbrev path (X : Simp) := functions (simplex 1) X

def ev (X : Simp) (i : Fin 2) : Map (path X) X where
  app t := t.app (const i _,Arrow.ident _)
  natural u t := t.natural u (const i _,Arrow.ident _)

def trace (t : PartialMap U (path X)) : PartialMap (line U) X where
  val w h := (t.val w.1 h).app (w.2,Arrow.ident _)
  natural := by
    intro m n u w h
    exact (congrArg (fun v : (path X).obj m => v.app (m := m) (u.comp w.2,Arrow.ident m))
      (t.natural u w.1 h)).trans ((t.val w.1 h).natural u (w.2,Arrow.ident n))

def pack (t : PartialMap (line U) X) : PartialMap U (path X) where
  val x h :=
    { app := fun w => t.val (K.act w.2 x,w.1) (U.stable w.2 h)
      natural := fun u w => (t.val_eq _ _ (congrArg (fun z => (z,u.comp w.1)) (K.comp u w.2 x).symm)).trans
        (t.natural u (K.act w.2 x,w.1) (U.stable w.2 h)) }
  natural u x _ := Map.ext fun w => t.val_eq _ _ (congrArg (fun z => (z,w.1)) (K.comp w.2 u x))

theorem pack_trace (t : PartialMap U (path X)) : pack (trace t) = t :=
  PartialMap.ext fun v h => Map.ext fun {m} w =>
    congrArg (fun r : (path X).obj m => r.app (m := m) (w.1,Arrow.ident m)) (t.natural w.2 v h)

theorem trace_pack (t : PartialMap (line U) X) : trace (pack t) = t :=
  PartialMap.ext fun w _ => t.val_eq _ _ (congrArg (fun z => (z,w.2)) (K.ident w.1))

theorem trace_inj {s t : PartialMap U (path X)} (e : trace s = trace t) : s = t :=
  (pack_trace s).symm.trans ((congrArg pack e).trans (pack_trace t))

def ExtendAt (X : Simp) (i : Fin 2) (u : Below U V) :=
  ∀ (a : PartialMap (line U) X) (b : PartialMap V X), along a i = b.restr u →
    ∃ d : PartialMap (line V) X, d.restr (mono u) = a ∧ along d i = b

theorem lifts (i : Fin 2) (u : Below U V) : Lifts (ev X i) u ↔ ExtendAt X i u := by
  constructor
  · intro l a b e
    obtain ⟨z,w,r⟩ := l (pack a) b
      ((congrArg (fun t => along t i) (trace_pack a)).trans e)
    exact ⟨trace z,(congrArg trace w).trans (trace_pack a),r⟩
  intro l a b e
  obtain ⟨z,w,r⟩ := l (trace a) b e
  exact ⟨pack z,trace_inj ((congrArg (fun t => t.restr (mono u)) (trace_pack z)).trans w),
    (congrArg (fun t => along t i) (trace_pack z)).trans r⟩

end PathObject
end WeakUnits.Pasting
