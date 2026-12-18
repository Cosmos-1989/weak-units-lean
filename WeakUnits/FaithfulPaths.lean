module
public import WeakUnits.DwyerKan
public import WeakUnits.InvertibleProduct

@[expose] public section

/-! # Full faithfulness and paths over specified endpoints -/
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

namespace DK
open Action (hom atPair pairFor pair_iff)
open Pasting (HEquiv SimpIso Homotopy Homotopic)
open Unital (outer)
open Unital.Repetition (ground)
variable {X Y T : Pre (wreath C)} (f : Transform X Y) {S : Support C}
    {a b c : (ob X).obj 0}

open Transport (arrows left right)
open Pasting.Arc (fibre to_fibre from_fibre)
variable {A : Boundary (restrict W.step X) Z} {s t u : (arr X).obj 0}

theorem rebase {V : Wide C} (B : Boundary (restrict V.step X) L) (h : Same A s t) :
    Same B s t := by
  apply Pasting.Arc.send (Pasting.identity _) h
  intro u v
  have z := still_ends v 0
  exact ⟨_,Boundary.Pair.ext (A := B) (b := (B.ends).constant
    ((edgeBase B).app (atEnd u 0)) 1) z.1 z.2⟩

theorem change_base {V : Wide C} (B : Boundary (restrict V.step X) L)
    (h : Invertible A s) : Invertible B s := by
  obtain ⟨v,i,j,⟨r,p,l⟩,⟨w,q,k⟩⟩ := h
  exact ⟨v,i,j,⟨r,p,rebase B l⟩,⟨w,q,rebase B k⟩⟩

abbrev slice (X : Pre (wreath C)) (a b : (ob X).obj 0) :=
  (fibre (edgeBase (ground X)) (pair X a b)).toSimp

def named (s : (arr X).obj 0) (l : (dom X).app s = a) (r : (cod X).app s = b) :
    (slice X a b).obj 0 :=
  ⟨s,(show (edgeBase (ground X)).app s = pair X a b from
    Boundary.Pair.ext (A := ground X) l r).trans ((ground X).ends.constant_zero _).symm⟩

theorem faithful (h : FullyFaithful f) (a b : (ob X).obj 0) :
    HEquiv (atFibre f a b C.pt) :=
  ((HEquiv.of_iso (fibreIso X a b C.pt).symm).comp (h a b C.pt)).comp
    (HEquiv.of_iso (fibreIso Y _ _ C.pt))

theorem reflect_same (h : FullyFaithful f) (l : (dom X).app s = (dom X).app t)
    (r : (cod X).app s = (cod X).app t)
    (p : Same (ground Y) ((arrows f).app s) ((arrows f).app t)) : Same (ground X) s t :=
  from_fibre (v := named s l r) (w := named t rfl rfl)
    ((faithful f h _ _).one (to_fibre p))

theorem lift_arrow (h : FullyFaithful f) {v : (arr Y).obj 0}
    (l : (dom Y).app v = sends f a) (r : (cod Y).app v = sends f b) :
    ∃ u, (dom X).app u = a ∧ (cod X).app u = b ∧ Same (ground Y) ((arrows f).app u) v := by
  obtain ⟨t,e⟩ := (faithful f h a b).onto (named v l r)
  have z : (edgeBase (ground X)).app t.val = pair X a b :=
    t.property.trans ((ground X).ends.constant_zero _)
  exact ⟨t.val,congrArg Boundary.Pair.left z,congrArg Boundary.Pair.right z,from_fibre e⟩
end DK
end
end Outer

end Positive
end WeakUnits.Theta
