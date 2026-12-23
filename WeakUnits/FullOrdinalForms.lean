module
public import WeakUnits.Prolongation

@[expose] public section

/-! # Factorization in the outer simplicial direction of a rectangular diagram -/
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

theorem factor (f : Arrow a b) :
    ∃ d, ∃ p : Arrow a d, ∃ r : Arrow d b, Surj p ∧ Increasing r ∧ p.comp r = f := by
  obtain ⟨d,r,h,e⟩ := Runs.enumerate b (Occurs f) ⟨_,occurs f 0 (Nat.zero_le _)⟩
    (by rintro _ ⟨i,l,rfl⟩;exact f.bound i l)
  obtain ⟨p,rfl⟩ := Runs.along h (f := f) (fun i => (e i).mpr)
  refine ⟨d,p,r,occurs_iff.mpr ?_,h,rfl⟩
  intro j l
  obtain ⟨i,k,w⟩ := (e _).mp (occurs r j l)
  exact ⟨i,k,h.mono (i := p.atV i k) (hi := p.bound i k) w⟩

theorem occurrence (h : Surj p) (u : Arrow b d) (i : Nat) :
    Occurs (p.comp u) i ↔ Occurs u i := by
  constructor
  · rintro ⟨j,k,rfl⟩
    exact occurs u _ _
  rintro ⟨j,k,rfl⟩
  obtain ⟨s,w,rfl⟩ := occurs_iff.mp h j k
  exact occurs (p.comp u) s w

theorem unique {d' : Nat} {v : Arrow a d'} {w : Arrow d' d} (h : Surj p)
    (l : Increasing u) (j : Surj v) (r : Increasing w) (e : p.comp u = v.comp w) :
    b = d' ∧ HEq p v ∧ HEq u w := by
  obtain ⟨k,a⟩ := Runs.unique l r fun i => (occurrence h u i).symm.trans
    ((iff_of_eq (congrArg (fun f => Occurs f i) e)).trans (occurrence j w i))
  subst d'
  obtain rfl := eq_of_heq a
  exact ⟨rfl,heq_of_eq (Increasing.cancel_right l e),HEq.rfl⟩

def forms (C : Cat) : Forms (lattice C) where
  reduced f := Surj f.1 ∧ Unital.Straight C _ _ f.2
  split := by
    rintro ⟨a,s⟩ ⟨b,t⟩ ⟨u,f⟩
    obtain ⟨d,p,r,h,l,rfl⟩ := factor u
    exact ⟨(d,s),(p,C.unit s),(r,f),⟨h,.identity⟩,⟨l,trivial⟩,Prod.ext rfl (C.left f)⟩
  unique := by
    rintro ⟨a,s⟩ ⟨b,t⟩ ⟨d,r⟩ ⟨e,z⟩ ⟨p,f⟩ ⟨u,g⟩ ⟨v,j⟩ ⟨w,l⟩ ⟨h,x⟩ m ⟨k,y⟩ o eq
    cases x
    cases y
    obtain ⟨rfl,t,r⟩ := unique h m.1 k o.1 (congrArg Prod.fst eq)
    obtain rfl := eq_of_heq t
    obtain rfl := eq_of_heq r
    exact ⟨rfl,HEq.rfl,heq_of_eq (Prod.ext rfl
      ((C.left g).symm.trans ((congrArg Prod.snd eq).trans (C.left l))))⟩

end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
