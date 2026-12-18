module
public import WeakUnits.FaithfulPaths

@[expose] public section

/-! # A fully faithful map reflects invertibility of arrows -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

open Action (triangle_dom triangle_cod)
variable (k : Binary (ground X)) (l : Binary (ground Y)) (h : FullyFaithful f)
include k l h

theorem pull_cancel (i : (cod X).app s = (dom X).app t)
    (j : (cod X).app t = (dom X).app s) {s' t' : (arr Y).obj 0}
    (v : Same (ground Y) ((arrows f).app s) s') (w : Same (ground Y) ((arrows f).app t) t')
    (p : Cancels (ground Y) s' t') : Cancels (ground X) s t := by
  obtain ⟨x,m⟩ := k.exists_tri i
  obtain ⟨y,n,e⟩ := p
  refine ⟨x,m,reflect_same f h ((triangle_dom m).trans (dom_one _).symm)
    ((triangle_cod m).trans (j.trans (cod_one _).symm)) ?_⟩
  have a : (dom Y).app s' = sends f ((dom X).app s) :=
    (same_ends v).1.symm.trans (Transport.left f s)
  exact (l.compose (m.map (f.level 0)) n v w).trans
    (e.trans (Rel.of_eq ((congrArg (one Y).app a).trans (f.natural _ _).symm)))

theorem reflect_inverse (v : Invertible (ground Y) ((arrows f).app s)) :
    Invertible (ground X) s := by
  obtain ⟨t,i,j,p,r⟩ := v
  obtain ⟨u,l₁,l₂,b⟩ := lift_arrow f h (i.symm.trans (Transport.right f _)) (j.trans (Transport.left f _))
  exact ⟨u,l₁.symm,l₂,pull_cancel f k l h l₁.symm l₂ (.refl _) b p,
    pull_cancel f k l h l₂ l₁.symm b (.refl _) r⟩
end DK
end
end Outer

end Positive
end WeakUnits.Theta
