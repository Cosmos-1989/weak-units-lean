module
public import WeakUnits.OrdinalSquare
public import WeakUnits.UnitRestriction

@[expose] public section

/-! # Unique removal of repetitions in the outer ordinal of a wreath map -/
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

inductive Straight (C : Cat) (x : C.Obj) : (y : C.Obj) → C.hom x y → Prop
  | identity : Straight C x x (C.unit x)

def allForms (C : Cat) : Forms (Wide.all C) where
  reduced := Straight C _ _
  split f := ⟨_,_,f,.identity,trivial,C.left f⟩
  unique := by
    intro x y z t a b c d u _ v _ e
    cases u
    cases v
    exact ⟨rfl,HEq.rfl,heq_of_eq ((C.left _).symm.trans (e.trans (C.left _)))⟩

abbrev outer (C : Cat) := (Wide.all C).step
def forms (C : Cat) : Forms (outer C) := (allForms C).wreath

structure Compressed (p : Hom A D) : Prop where
  onto : Surj p.outer
  retained : ∀ i j h, Straight C (A.slot i) (D.slot j) (p.inner i j h)

theorem straight_code {f : C.hom x y} (h : Straight C x y f) :
    (allForms C).code f = ⟨x,C.unit x⟩ := by
  cases h
  exact (allForms C).retract (a := C.unit x) Straight.identity

theorem compressed {p : Hom A D} (h : (forms C).reduced p) : Compressed p := by
  change (allForms C).Reduced p at h
  refine ⟨Ordinal.occurs_iff.mpr ?_,h.2.1⟩
  intro j l
  apply Classical.byContradiction
  intro e
  obtain ⟨i,k,v,a,b,r,_⟩ := Runs.change_point j l e h.1
  exact h.2.2 i k v a b r ((straight_code (h.2.1 i k a)).trans
    (straight_code (h.2.1 i v b)).symm)

variable {p : Hom A D} {v : Hom D S}

theorem upper_cancel {f g : Hom D S} (h : Compressed p)
    (e : mul p f = mul p g) : f = g := by
  refine Hom.ext (Ordinal.by_vtx ?_) ?_
  · intro j
    obtain ⟨i,rfl⟩ := h.onto j
    exact congrArg (fun z => atVertex z.outer i) e
  intro j k a b
  obtain ⟨i,l⟩ := Support.Ordinal.onto (Ordinal.active h.onto) j
  have t := (component p f i j k l a (compose_cross l a)).symm.trans
    ((Support.Wreath.inner_eq e i k _ (compose_cross l b)).trans (component p g i j k l b _))
  have z {x y s : C.Obj} {u : C.hom x y} {d r : C.hom y s} (q : Straight C x y u)
      (w : C.mul u d = C.mul u r) : d = r := by
    cases q
    exact (C.left _).symm.trans (w.trans (C.left _))
  exact z (h.retained i j l) t

end
end Unital

end Positive
end WeakUnits.Theta
