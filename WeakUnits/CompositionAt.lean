module
public import WeakUnits.BinaryComposition
public import WeakUnits.RealizedUnits
public import WeakUnits.CompletedEquivalence

@[expose] public section

/-! # Evaluating a realized composition at an object in one input -/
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

variable {D : Pre C}

def Computes (u : Transform (inputs X a b c) (hom X a c)) :=
  ((pairs X a b c).maps (hom X a c)).cls ((project X a b c).thenMap u).plain =
    ((pairs X a b c).maps (hom X a c)).cls (multiply X a b c).plain

theorem Computes.at_pair {u : Transform (inputs X a b c) (hom X a c)} (e : Computes u)
    (f : Transform P (hom X a b)) (g : Transform P (hom X b c)) :
    ((composites f g).maps (hom X a c)).cls ((base f g).thenMap ((f.pair g).thenMap u)).plain =
    ((composites f g).maps (hom X a c)).cls (output f g).plain :=
  congrArg ((precompose (fromLeft X a b c) (fromRight X a b c) (f.pair g)).into _).components e

theorem IsIdentity.same {p q : Transform D P} (h : IsIdentity p q) (k : InjectiveFibrant P) :
    (D.maps P).cls p.plain = (D.maps P).cls q.plain := by
  obtain ⟨_,R,l,r,i,s,e,d,v,w,z⟩ := h
  have u : Equiv s := Equiv.cancel_right e (w.symm ▸ Equiv.keep _)
  have j : (R.maps P).cls l.plain = (R.maps P).cls r.plain :=
    (Entire.into_equiv (f := s) u k).one (congrArg (fun x => (P.maps P).cls x.plain)
      (w.trans z.symm))
  rw [← d,← v]
  exact congrArg (i.into P).components j

theorem Computes.identity {u : Transform (inputs X a b c) (hom X a c)} (e : Computes u)
    (k : InjectiveFibrant (hom X a c))
    (f : Transform (hom X a c) (hom X a b)) (g : Transform (hom X a c) (hom X b c))
    (h : IsIdentity (base f g) (output f g)) :
    ((hom X a c).maps (hom X a c)).cls ((f.pair g).thenMap u).plain =
      ((hom X a c).maps (hom X a c)).cls (keep _).plain :=
  (Entire.into_equiv (f := base f g) h.1 k).one ((e.at_pair f g).trans (h.same k).symm)
end Action
end
end Outer

end Positive
end WeakUnits.Theta
