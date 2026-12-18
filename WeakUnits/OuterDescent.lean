module
public import WeakUnits.OuterFactor

@[expose] public section

/-! # Descent of arrows along outer repetitions and uniqueness of the induced map -/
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

theorem Straight.extend {f : C.hom x y} (s : Straight C x y f) {z : C.Obj} (g : C.hom x z) :
    ∃ r, C.mul f r = g := by
  cases s
  exact ⟨g,C.left _⟩

theorem Straight.before {f : C.hom x y} (s : Straight C x y f) {z : C.Obj} (g : C.hom z y) :
    ∃ r, C.mul r f = g := by
  cases s
  exact ⟨g,C.right _⟩

theorem Straight.cancel {f : C.hom x y} (s : Straight C x y f) {z : C.Obj}
    {g r : C.hom z x} (e : C.mul g f = C.mul r f) : g = r := by
  cases s
  exact (C.right _).symm.trans (e.trans (C.right _))

theorem descend (p : Hom A D) (h : Compressed p) (w : Hom A E) (v : Arrow D.len E.len)
    (z : p.outer.comp v = w.outer) :
    ∃ g : Hom D E, g.outer = v ∧ mul p g = w := by
  have y (j k) (b : Cross v j k) :
      ∃ u : C.hom (D.slot j) (E.slot k), ∀ i (a : Cross p.outer i j) (l : Cross w.outer i k),
        C.mul (p.inner i j a) u = w.inner i k l := by
    obtain ⟨i,a⟩ := Support.Ordinal.onto (Ordinal.active h.onto) j
    obtain ⟨u,t⟩ := (h.retained _ _ a).extend
      (w.inner i k (Support.Wreath.reindex z (compose_cross a b)))
    refine ⟨u,?_⟩
    intro i' a' l
    obtain rfl := same_slot a a'
    exact t
  let g : Hom D E := ⟨v,fun j k b => (y j k b).choose⟩
  refine ⟨g,rfl,Hom.ext z ?_⟩
  intro i k b l
  obtain ⟨j,a,d⟩ := split_cross (f := p.outer) (g := v) b
  exact (component p g i j k a d b).trans ((y j k d).choose_spec i a l)

theorem descended {p : Hom A D} (h : Compressed p) {v : Hom D S} {q : Hom E S}
    (l : Increasing v.outer) (r : Increasing q.outer) (w : Hom A E)
    (e : mul w q = mul p v) :
    ∃ g : Hom D E, Increasing g.outer ∧ mul p g = w ∧ mul g q = v := by
  have incl (j) (g : Runs.Occurs v.outer j) : Runs.Occurs q.outer j := by
    obtain ⟨k,b,rfl⟩ := g
    obtain ⟨i,a,t⟩ := Ordinal.occurs_iff.mp h.onto k b
    exact ⟨_,w.outer.bound i a,(congrArg (fun z => z.outer.atV i a) e).trans (Runs.atV_eq _ t)⟩
  obtain ⟨u,c⟩ := Runs.along r incl
  have d : p.outer.comp u = w.outer := Increasing.cancel_right r
    ((congrArg (Arrow.comp p.outer) c).trans (congrArg Hom.outer e).symm)
  obtain ⟨g,a,b⟩ := descend p h w u d
  refine ⟨g,a.symm ▸ Increasing.cancel (g := q.outer) (c.symm ▸ l),b,upper_cancel h ?_⟩
  rw [← Theta.assoc,b,e]

end
end Unital

end Positive
end WeakUnits.Theta
