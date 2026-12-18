module
public import WeakUnits.MarkedInverse
public import WeakUnits.ExtensionCounit
public import WeakUnits.UnitMarking

@[expose] public section

/-! # Marked components correspond precisely to units after recovery -/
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

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

variable (A : Marks B P)

def marking : Marking B P := ⟨fun i u => (A.sub i).has u⟩

def Unique : Prop :=
  ∀ i, ∃ s : C.hom (B.lower i) (B.upper i), ∃ l : W.has s, C.mul s (B.arrow i) = C.unit _ ∧
    ∀ u v, (A.sub i).has (m := 0) u → (A.sub i).has (m := 0) v →
      (P.obj _).cls ((P.act s l).app u) = (P.obj _).cls ((P.act s l).app v) →
        (P.obj _).cls u = (P.obj _).cls v

theorem correspondence {X : Pre C} (f : Mor (restrict W X) P) (h : Unique A) (e : f.Weak)
    (m : ∀ i (v : (X.obj (B.lower i)).obj 0), (A.sub i).has ((f.val _).app ((X.act (B.arrow i)).app v))) :
    Marking.Matches (marks W B X) (marking A) f := by
  constructor
  · rintro i _ ⟨t,rfl⟩
    exact ⟨_,m i t,rfl⟩
  intro i v w
  obtain ⟨s,l,c,q⟩ := h i
  obtain ⟨u,r⟩ := (e _).onto ((P.act s l).app v)
  refine ⟨_,⟨u,rfl⟩,q _ v (m i u) w ?_⟩
  have z : (X.act s).app ((X.act (B.arrow i)).app u) = u :=
    (X.comp _ _ _).trans ((congrArg (fun a => (X.act a).app u) c).trans (X.ident _))
  exact (congrArg (P.obj _).cls ((f.natural s l _).symm.trans (congrArg (f.val _).app z))).trans r

theorem realize (k : Fibrant P) (u : ∀ x, KanObject (P.obj x)) (r : Recovered A) (q : Unique A)
    (l : Fibrant (source A)) :
    ∃ p : Mor P (source A), p.Weak ∧ Marking.Matches (marking A) (marks W B (model A)) p := by
  obtain ⟨f,e,t⟩ := counit_weak A k u r
  have a := correspondence A (X := model A) f q e (fun i v =>
    A.closed i ((t _).same _).symm (marked A i v))
  obtain ⟨g,w,h,_⟩ := a.inverse e l k
  exact ⟨g,w,h⟩

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
