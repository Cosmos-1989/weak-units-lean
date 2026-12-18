module
public import WeakUnits.InjectiveChange

@[expose] public section

/-! # Lifting a diagram by prescribing labels at its vertices -/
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

open Pasting (PartialMap SimpIso)
open Pasting.Arc (fibre)
open Pasting.Families (pi)
open Repetition (ground)
open Bar.Diagram.NatMap (kan_seq)
variable {f : Transform X Y} {B₀ : Support C}

variable {D : SetPre (wreath C)} {P Q : Part D}
    {U L : Pasting.Sub K} {Y : Pre (wreath C)}

def siteTag (s : D.obj S) (i : Vtx S.len) :=
  D.res (vertex S i.val (Nat.le_of_lt_succ i.isLt)) s

theorem siteTag_acts (s : D.obj S) (u : Hom A S) (i : Vtx A.len) :
    siteTag (D.res u s) i = siteTag s (Ordinal.atVertex u.outer i) :=
  (D.comp _ _ s).trans (congrArg (fun f => D.res f s) (vertex_mul _ _ _))

variable (p : Label P (power X U))
    (t : ∀ s : D.obj (pt C), P.has s → PartialMap U V)
    (h : ∀ s l, (t s l).post q = p.val s l)

def paint : Label P (power (obj q) U) where
  val s l :=
    { val := fun x a => ⟨(p.val s l).val x a,fun _ i =>
        (t (siteTag s i) (P.stable _ l)).val x a,fun _ i =>
        Pasting.val_eq ((h _ _).trans (p.natural _ s l)) x a⟩
      natural := fun u x a => Labels.ext ((p.val s l).natural u x a)
        fun _ i => (t (siteTag s i) (P.stable _ l)).natural u x a }
  natural := by
    intro A S u s l
    apply PartialMap.ext
    intro n x a
    refine Labels.ext (Pasting.val_eq (p.natural u s l) x a) ?_
    intro _ i
    have d {s r} (v : P.has s) (w : P.has r) (e : s = r) :
        (t s v).val x a = (t r w).val x a := by cases e; rfl
    exact d _ _ (siteTag_acts s u i)

def unpaint (v : Label P (power (obj q) U)) : Label P (power X U) where
  val s l := (v.val s l).post ((forget q).val _)
  natural u s l := PartialMap.ext fun x a => congrArg Labels.val
    (Pasting.val_eq (v.natural u s l) x a)

theorem unpaint_paint (h : ∀ s l, (t s l).post q = p.val s l) :
    unpaint q (paint q p t h) = p := rfl

end Change

end
end Unital

end Positive
end WeakUnits.Theta
