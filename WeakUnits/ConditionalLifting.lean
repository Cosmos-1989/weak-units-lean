module
public import WeakUnits.Cobase

@[expose] public section

/-! # Relative lifting after a cobase change with prescribed boundary values -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

namespace Cobase
variable (a : Transform X Y) (b : Transform X Z)

open Pasting (PartialMap TrivialFibration)
variable {U V : Pasting.Sub K}

def Conditional (T : Pre C) : Prop :=
  ∀ {K : Simp} {U V : Pasting.Sub K} (i : Pasting.Below U V)
    (s : PartialMap U (Y.maps T)) (t : PartialMap V (Z.maps T)),
    s.post (a.into T) = (t.post (b.into T)).restr i →
    ∃ q : PartialMap V (Y.maps T), q.restr i = s ∧ q.post (a.into T) = t.post (b.into T)

theorem trivial (h : Conditional a b T) : TrivialFibration ((right a b).into T) := by
  intro K U V i
  apply (lift_iff _ _ _).mpr
  intro u v e
  let p := left a b
  let j := right a b
  let f := p.thenMap v
  have l : a.thenMap f = (b.thenMap u).thenMap (T.varyRight i.embed) :=
    (congrArg (fun w => w.thenMap v) (pushout a b).comm).trans
      (congrArg (fun w => b.thenMap w) e.symm)
  obtain ⟨q,c,d⟩ := h i (uncurry f) (uncurry u) (congrArg (uncurry (U := U)) l)
  have r : a.thenMap (curry q) = b.thenMap u :=
    (curry_post _ _).trans ((congrArg curry d).trans
      ((curry_post b _).symm.trans (congrArg (fun w => b.thenMap w) (curry_uncurry u))))
  obtain ⟨w,h1,h2⟩ := (pushout a b).glue _ _ r
  refine ⟨w,h2,(pushout a b).unique ?_ ?_⟩
  · exact (congrArg (fun g => g.thenMap (T.varyRight i.embed)) h1).trans
      ((congrArg curry c).trans (curry_uncurry f))
  exact (congrArg (fun g => g.thenMap (T.varyRight i.embed)) h2).trans e

theorem extensions (h : Extends (right a b) T) (u : Transform Z T) :
    ∃ f : Transform Y T, a.thenMap f = b.thenMap u := by
  obtain ⟨w,e⟩ := h u
  exact ⟨(left a b).thenMap w,(congrArg (fun r => r.thenMap w) (pushout a b).comm).trans
    (congrArg (fun r => b.thenMap r) e)⟩

end Cobase

end
end SmallObject
end WeakUnits.Theta
