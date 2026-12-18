module
public import WeakUnits.OuterDescent

@[expose] public section

/-! # Wreath expansions with terminal inner shapes at the repeated vertices -/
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

def Lost (p : Arrow n m) (i : Fin n) := ¬ ∃ j, Cross p i j

structure Padded (p : Hom A D) : Prop extends Compressed p where
  dropped : ∀ i, Lost p.outer i → A.slot i = C.pt

theorem exact_padding (D : Shape C) (p : Arrow m D.len) (h : Surj p) :
    ∃ d : Fin m → C.Obj, ∃ r : Hom (Shape.mk m d) D, Padded r ∧ r.outer = p := by
  have y (i : Fin m) :
      ∃ x : C.Obj, (Lost p i → x = C.pt) ∧ ∀ j, Cross p i j →
        ∃ f, Straight C x (D.slot j) f := by
    by_cases g : ∃ j, Cross p i j
    · obtain ⟨j,w⟩ := g
      refine ⟨D.slot j,fun e => (e ⟨j,w⟩).elim,?_⟩
      intro k b
      obtain rfl := Ordinal.unique h w b
      exact ⟨_,.identity⟩
    exact ⟨C.pt,fun _ => rfl,fun j w => (g ⟨j,w⟩).elim⟩
  let A : Shape C := ⟨m,fun i => (y i).choose⟩
  let r : Hom A D := ⟨p,fun i j w => ((y i).choose_spec.2 j w).choose⟩
  exact ⟨A.slot,r,⟨⟨h,fun i j w => ((y i).choose_spec.2 j w).choose_spec⟩,
    fun i => (y i).choose_spec.1⟩,rfl⟩

namespace Padded
variable {p : Hom A D} (h : Padded p)

include h in
theorem cancel {u v : Hom E A} (w : u.outer = v.outer) (e : mul u p = mul v p) : u = v := by
  have final {x y : C.Obj} (g : y = C.pt) (a b : C.hom x y) : a = b := by
    subst y
    exact (C.unique _).trans (C.unique _).symm
  apply Hom.ext w
  intro i j a b
  by_cases g : ∃ k, Cross p.outer j k
  · obtain ⟨k,d⟩ := g
    apply (h.retained j k d).cancel
    exact (component u p _ _ _ a d (compose_cross a d)).symm.trans
      ((Support.Wreath.inner_eq e i k _ (compose_cross b d)).trans (component v p _ _ _ b d _))
  exact final (h.dropped j g) _ _

include h in
theorem cartesian (u : Arrow E.len A.len) (f : Hom E D) (w : u.comp p.outer = f.outer) :
    ∃ v : Hom E A, v.outer = u ∧ mul v p = f := by
  have final {x y : C.Obj} (g : y = C.pt) : ∃ f : C.hom x y, True := by
    subst y
    exact ⟨C.last _,trivial⟩
  have y (i j) (a : Cross u i j) : ∃ r : C.hom (E.slot i) (A.slot j),
      ∀ k (d : Cross p.outer j k) (b : Cross f.outer i k),
        C.mul r (p.inner j k d) = f.inner i k b := by
    by_cases t : ∃ k, Cross p.outer j k
    · obtain ⟨k,d⟩ := t
      obtain ⟨r,g⟩ := (h.retained _ _ d).before
        (f.inner i k (Support.Wreath.reindex w (compose_cross a d)))
      refine ⟨r,?_⟩
      intro l b e
      obtain rfl := Ordinal.unique h.onto d b
      exact g
    obtain ⟨r,_⟩ := final (x := E.slot i) (h.dropped j t)
    exact ⟨r,fun k l => (t ⟨k,l⟩).elim⟩
  let v : Hom E A := ⟨u,fun i j a => (y i j a).choose⟩
  refine ⟨v,rfl,Hom.ext w ?_⟩
  intro i k b l
  obtain ⟨j,a,d⟩ := split_cross (f := u) (g := p.outer) b
  exact (component v p i j k a d b).trans ((y i j a).choose_spec k d l)

end Padded

end
end Unital

end Positive
end WeakUnits.Theta
