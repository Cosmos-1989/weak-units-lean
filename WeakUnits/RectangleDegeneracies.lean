module
public import WeakUnits.FullOrdinalForms
public import WeakUnits.FullRestriction

@[expose] public section

/-! # All degeneracy operators out of a uniform shape are rectangular -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Full
open Unital.Ordinal (Surj atVertex occurs_iff)
open Runs (Occurs occurs)
variable {p : Arrow a b} {u : Arrow b d}

theorem image (t : C.Obj) (h : Surj p) :
    (Unital.forms C).reduced (uniform p (C.unit t)) := by
  change (Unital.allForms C).Reduced _
  refine ⟨Unital.Ordinal.active h,fun _ _ _ => Unital.Straight.identity,?_⟩
  intro i j l v w z
  have o : j.val = l.val := congrArg Fin.val (Unital.Ordinal.unique h v w)
  omega

theorem straight_target {f : C.hom s t} (h : Unital.Straight C s t f) : t = s := by
  cases h
  rfl

theorem straight_unit {f : C.hom t t} (h : Unital.Straight C t t f) : f = C.unit t := by
  cases h
  rfl

theorem uniform_target {S : Shape C} {f : Hom (block a s) S}
    (h : Unital.Compressed f) : S = block S.len s := by
  rcases S with ⟨b,g⟩
  have e : g = fun _ => s := by
    funext j
    obtain ⟨i,k⟩ := Support.Ordinal.onto (Unital.Ordinal.active h.onto) j
    exact straight_target (h.retained i j k)
  subst g
  rfl

theorem uniform_compressed {f : Hom (block a s) (block b s)}
    (h : Unital.Compressed f) : f = uniform f.outer (C.unit s) :=
  Hom.ext rfl fun i j v _ => straight_unit (h.retained i j v)

theorem exact_forms (C : Cat) :
    (index C).ExactForms (forms C) (Unital.forms C) where
  image := by
    rintro ⟨a,s⟩ ⟨b,t⟩ ⟨u,f⟩ ⟨h,k⟩
    cases k
    exact image s h
  lift := by
    rintro ⟨a,s⟩ ⟨b,g⟩ f h
    have w := Unital.compressed h
    have e : g = fun _ => s := eq_of_heq (Shape.mk.inj (uniform_target w)).2
    subst g
    exact ⟨(b,s),(f.outer,C.unit s),⟨w.onto,.identity⟩,rfl,
      heq_of_eq (uniform_compressed w).symm⟩
  one := by
    rintro ⟨a,s⟩ ⟨b,t⟩ ⟨c,r⟩ ⟨p,f⟩ ⟨u,g⟩ ⟨_,k⟩ ⟨_,l⟩ e j
    cases k
    cases l
    have z : b = c := congrArg Shape.len e
    subst c
    have q : p = u := congrArg Hom.outer (eq_of_heq j)
    subst u
    exact ⟨rfl,HEq.rfl⟩


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
