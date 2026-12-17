module
public import WeakUnits.RunFactors

@[expose] public section

/-! # Recovering every reduced inner shape and both arrows from the composite -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

variable {T : Shape C} {a : Hom X Y} {b : Hom Y Z} {c : Hom X T} {d : Hom T Z}

theorem range (u : F.Reduced a) (v : W.step.has b) (l) :
    Occurs b.outer l ↔ Mark (F.colors (mul a b)) l :=
  mark_iff u.1 v.1 (F.expand a b v) u.2.2 l

theorem outer (u : F.Reduced a) (v : W.step.has b)
    (w : F.Reduced c) (h : W.step.has d) (e : mul a b = mul c d) :
    Y.len = T.len ∧ HEq b.outer d.outer := by
  refine Runs.unique v.1 h.1 ?_
  intro l
  rw [F.range u v,F.range w h,e]

theorem inners (u : F.Reduced a) (v : W.step.has b)
    (w : F.Reduced c) (h : W.step.has d) (e : mul a b = mul c d)
    {i j l k} (p : Cross a.outer i j) (q : Cross b.outer j k)
    (s : Cross c.outer i l) (t : Cross d.outer l k) :
    Y.slot j = T.slot l ∧ HEq (a.inner _ _ p) (c.inner _ _ s) ∧
      HEq (b.inner _ _ q) (d.inner _ _ t) :=
  F.unique (u.2.1 _ _ p) (v.2 _ _ q) (w.2.1 _ _ s) (h.2 _ _ t)
    ((component a b i j k p q (compose_cross p q)).symm.trans
      ((Support.Wreath.inner_eq e i k _ (compose_cross s t)).trans (component c d i l k s t _)))

theorem same_shape (u : F.Reduced a) (v : W.step.has b)
    (w : F.Reduced c) (h : W.step.has d) (e : mul a b = mul c d) : Y = T := by
  obtain ⟨l,r⟩ := F.outer u v w h e
  obtain ⟨m,s⟩ := Y
  obtain ⟨n,t⟩ := T
  change m = n at l
  subst n
  have g : b.outer = d.outer := eq_of_heq r
  have f : a.outer = c.outer := by
    apply Increasing.cancel_right (f := a.outer) (g := c.outer) (b := b.outer) v.1
    exact (congrArg Hom.outer e).trans (congrArg (Arrow.comp c.outer) g.symm)
  apply congrArg (Shape.mk m)
  funext j
  obtain ⟨i,x⟩ := Support.Ordinal.onto u.1 j
  obtain ⟨k,y⟩ := Increasing.hits v.1 j
  exact (F.inners u v w h e x y (Support.Wreath.reindex f x) (Support.Wreath.reindex g y)).1

theorem wreath_unique (u : F.Reduced a) (v : W.step.has b)
    (w : F.Reduced c) (h : W.step.has d) (e : mul a b = mul c d) :
    Y = T ∧ HEq a c ∧ HEq b d := by
  obtain rfl := F.same_shape u v w h e
  have g : b.outer = d.outer := eq_of_heq (F.outer u v w h e).2
  have f : a.outer = c.outer := Increasing.cancel_right v.1 ((congrArg Hom.outer e).trans
    (congrArg (Arrow.comp c.outer) g.symm))
  refine ⟨rfl,heq_of_eq (Hom.ext f ?_),heq_of_eq (Hom.ext g ?_)⟩
  · intro i j x y
    obtain ⟨k,l⟩ := Increasing.hits v.1 j
    exact eq_of_heq (F.inners u v w h e x l y (Support.Wreath.reindex g l)).2.1
  intro j k x y
  obtain ⟨i,l⟩ := Support.Ordinal.onto u.1 j
  exact eq_of_heq (F.inners u v w h e l x (Support.Wreath.reindex f l) y).2.2

noncomputable def wreath : Forms W.step where
  reduced := F.Reduced
  split := F.wreath_split
  unique u v w h := F.wreath_unique u v w h

end Forms
end Positive
end WeakUnits.Theta
