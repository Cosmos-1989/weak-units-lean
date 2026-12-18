module
public import WeakUnits.VertexConditions

@[expose] public section

/-! # Boundary tests for the restriction to selected components -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Frame
open Pasting (PartialMap Sub val_eq)
variable {A B : Sub K} {U V : Sub L}

variable (a : Transform X Y) (u : Pasting.Below A B)

theorem detect {E : Sub (Y.maps T)} (m : Mono a) (h : FullOnVertices E)
    (v : ∀ t : K.obj 0, B.has t → A.has t)
    (g : Transform (object a u.embed) Z)
    (b : ∀ s : Transform (object a u.embed) T, Condition a u E s →
      ∃ q : Transform Z T, g.thenMap q = s)
    (k : Extends (based a u g).inc T) :
    Pasting.Lifts (E.incl.thenMap (a.into T)) u := by
  intro s t e
  let p := s.post E.incl
  obtain ⟨w,l,r⟩ := (pushout a u.embed m u.one).glue (Tensor.uncurry p)
    (Tensor.uncurry t) (congrArg Tensor.uncurry e)
  have y : Tensor.curry ((edge a u.embed).thenMap w) = p :=
    (congrArg Tensor.curry l).trans (Tensor.curry_uncurry p)
  obtain ⟨d,q⟩ := b w (fun x z => (val_eq y x z).symm ▸ (s.val x z).property)
  obtain ⟨c,f⟩ := Cobase.extensions _ _ k d
  replace f := f.trans q
  have l' : (Tensor.curry c).restr u = p := by
    apply Tensor.uncurry_inj
    rw [Tensor.uncurry_restr,Tensor.uncurry_curry]
    exact (congrArg (fun z => (edge a u.embed).thenMap z) f).trans l
  have r' : (Tensor.curry c).post (a.into T) = t := by
    apply Tensor.uncurry_inj
    rw [Tensor.uncurry_post,Tensor.uncurry_curry]
    exact (congrArg (fun z => (side a u.embed).thenMap z) f).trans r
  have ins : Lands E (Tensor.curry c) := by_vertices h (Tensor.curry c)
    (fun x z => (val_eq l' x (v x z)).symm ▸ (s.val x (v x z)).property)
  exact ⟨codomain E _ ins,PartialMap.ext fun x z => Subtype.ext (val_eq l' x z),r'⟩

open Pasting.Skeleta (boundary attachBoundary)

theorem all_vertices (n) (t : (simplex (n+1)).obj 0) (_ : (Pasting.full _).has t) :
    (boundary (n+1)).has t := by
  intro w
  have h := Bar.String.bounds w
  have e : Arrow.first t = Arrow.last t := rfl
  exact Nat.succ_ne_zero n (h.2.symm.trans (e.symm.trans h.1))

theorem reduce {D M : Simp} (p : Map D M)
    (q : Map M D) (e : q.thenMap p = Pasting.identity M)
    (k : ∀ n, Pasting.Lifts p (attachBoundary (n+1))) : TrivialFibration p := by
  apply Pasting.Skeleta.trivial_iff.mpr
  intro n
  cases n with
  | succ n => exact k n
  | zero =>
    intro s t _
    refine ⟨t.post q,PartialMap.ext ?_,congrArg (fun w => t.post w) e⟩
    intro m a h
    obtain ⟨j,b,_⟩ := Pasting.Skeleta.smaller (p := a) h
    exact False.elim (Nat.not_lt_zero j b)

end Frame

end
end Entire
end Positive
end WeakUnits.Theta
