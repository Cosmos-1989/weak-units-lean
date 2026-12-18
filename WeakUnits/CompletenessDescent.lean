module
public import WeakUnits.SaturationDescent
public import WeakUnits.CompleteTransfer

@[expose] public section

/-! # Descent of iterated completeness through cartesian covers -/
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

open Pasting.BaseChange (Pull Covers)
open Pasting.ComponentsOf (move_image)
open Action (pattern pattern_iff sideAt)

structure CartesianCover {X Y : Pre C} (p : Transform X Y) : Prop where
  onto : ∀ x, Covers (p.val x)
  pull : ∀ {x y} (f : C.hom x y), Pull (X.act f) (Y.act f) (p.val y) (p.val x)

namespace CartesianCover
variable {Y : Pre (wreath C)} {B : Boundary (restrict W.step Y) L} {S : Support C}
    {p : Transform X Y}

theorem next (h : CartesianCover p) : CartesianCover (Transport.underMap p) :=
  ⟨fun x => h.onto (susp x),fun f => h.pull (up f)⟩

theorem complete (h : CartesianCover p) (g : Good A S.wreathSystem) (k : Complete A)
    (d : Good B S.wreathSystem) (b : KanObject L) : Complete B := by
  have c := h.pull (Strings.source C.pt)
  have l : KanFibration (p.val (susp C.pt)) := (h.onto _).1
  have w : KanObject (arr Y) := KanFibration.domain (d.kan _) b
  have e {n} (t : (ob X).obj n) :
      (p.val (susp C.pt)).app ((one X).app t) = (one Y).app ((p.val (pt C)).app t) :=
    p.natural ((wreath C).last _) _
  refine ⟨Pasting.BaseChange.descend c dom_one dom_one e l w (h.onto _)
    (g.tests.source C.pt) k.test,?_⟩
  intro f z
  obtain ⟨t,rfl,u,v⟩ := pattern d z
  obtain ⟨s,rfl⟩ := (h.onto (rep C.pt 3)).2 t
  have a (i j : Nat) (r : i ≤ j) (y : j ≤ 3) :
      (one Y).saturation.has ((sideAt Y i j r y).app ((p.val _).app s)) ↔
      (one X).saturation.has ((sideAt X i j r y).app s) := by
    have m : (p.val (susp C.pt)).app ((sideAt X i j r y).app s) =
        (sideAt Y i j r y).app ((p.val _).app s) := p.natural _ _
    erw [← m]
    exact ⟨Pasting.BaseChange.reflects c dom_one dom_one e l w,move_image e⟩
  exact (a 1 2 _ _).mpr ((pattern_iff g k).mpr
    ⟨s,rfl,(a 0 2 _ _).mp u,(a 1 3 _ _).mp v⟩)

theorem total {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) Z}
    {B : Boundary (restrict (site n) Y) L} {p : Transform X Y}
    (h : CartesianCover p) (g : Good A (Support.thetaSystem n)) (t : Total n X A)
    (d : Good B (Support.thetaSystem n)) (b : KanObject L) : Total n Y B := by
  induction n generalizing Z L with
  | zero => trivial
  | succ n ih =>
    exact ⟨h.complete g t.first d b,
      ih (X := under X) (Y := under Y) h.next g.next t.next d.next (d.tests.ends_kan b)⟩

end CartesianCover
end
end Outer

end Positive
end WeakUnits.Theta
