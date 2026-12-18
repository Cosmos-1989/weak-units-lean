module
public import WeakUnits.QualifiedFibres
public import WeakUnits.WhiskeringEquivalence

@[expose] public section

/-! # Attaching one suspension between two previously specified vertices -/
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

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

namespace Param
open Unital.Repetition (ground)
variable {a b c d : (ob X).obj 0} {R : Shape C}

open Pasting.Arc (fibre)
open Pasting.Lifting (onFibre Qualified)
abbrev Sieve (R : Shape C) := Part (yo (C := wreath C) R)

structure Slot (I J : Sieve R) (w : Hom (susp x) R) : Prop where
  old : Below I J
  land : J.has w
  ends : ∀ {B} (u : Hom B (susp x)), I.has (Theta.mul u w) ↔ u.outer.last = u.outer.first
  cover : ∀ {B} (f : Hom B R), J.has f → ¬ I.has f → ∃ u : Hom B (susp x), Theta.mul u w = f
  mono : ∀ {B} (u v : Hom B (susp x)), Theta.mul u w = Theta.mul v w → u = v

variable {I J : Sieve R} {w : Hom (susp x) R}

def tips (x : C.Obj) : Sieve (susp x) where
  has u := u.outer.last = u.outer.first
  stable f u e := by rw [constant_iff u e]; rfl

namespace Slot
variable (s : Slot I J w)

def attach : Attachment I J (fun _ : Unit => yo (C := wreath C) (susp x)) (fun _ => tips x) where
  atCell _ := yoneda _ w
  old := s.old
  land _ u := J.stable u s.land
  boundary _ u := s.ends u
  cover f a b := ⟨(),s.cover f a b⟩
  separate _ _ u v _ _ e := congrArg (Sigma.mk ()) (s.mono u v e)

def start (z : (Site.space I X).obj 0) : (ob X).obj 0 :=
  z.val _ ((s.ends (source x)).mpr rfl)
def stop (z : (Site.space I X).obj 0) : (ob X).obj 0 :=
  z.val _ ((s.ends (target x)).mpr rfl)

def read (z : (Site.space I X).obj 0) : Map (fibre (Site.select X s.old) z).toSimp
    (Room X x (s.start z) (s.stop z)) where
  app p := ⟨p.val.val w s.land,
    (p.val.natural (source x) w s.land).symm.trans
      (Label.at_eq p.property _ ((s.ends (source x)).mpr rfl)),
    (p.val.natural (target x) w s.land).symm.trans
      (Label.at_eq p.property _ ((s.ends (target x)).mpr rfl))⟩
  natural _ _ := rfl

theorem one (z : (Site.space I X).obj 0) (n : Nat) : Function.Injective (@(s.read z).app n) := by
  intro a b e
  apply Subtype.ext
  apply Label.ext
  intro B f h
  by_cases t : I.has f
  · exact (Label.at_eq a.property f t).trans (Label.at_eq b.property f t).symm
  obtain ⟨u,rfl⟩ := s.cover f h t
  exact (a.val.natural u _ s.land).trans ((congrArg (X.act u).app
    (congrArg Subtype.val e)).trans (b.val.natural u _ s.land).symm)

end Slot

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
