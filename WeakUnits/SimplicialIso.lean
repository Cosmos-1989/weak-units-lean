module
public import WeakUnits.FibreTruncation

@[expose] public section

/-! # Isomorphisms and transport of discrete component models -/
namespace WeakUnits.Pasting
variable {X Y Z : Simp} {m n : Nat}

structure SimpIso (X Y : Simp) where
  to : Map X Y
  inv : Map Y X
  left : ∀ {n} (x : X.obj n), inv.app (to.app x) = x
  right : ∀ {n} (y : Y.obj n), to.app (inv.app y) = y

namespace SimpIso
variable (i : SimpIso X Y)

def symm : SimpIso Y X := ⟨i.inv,i.to,i.right,i.left⟩

def seq (j : SimpIso Y Z) : SimpIso X Z where
  to := i.to.thenMap j.to
  inv := j.inv.thenMap i.inv
  left t := (congrArg i.inv.app (j.left _)).trans (i.left t)
  right t := (congrArg j.to.app (i.right _)).trans (j.right t)

theorem one (n) : Function.Injective (@i.to.app n) :=
  fun {x y} e => (i.left x).symm.trans ((congrArg i.inv.app e).trans (i.left y))

theorem onto (n) (x : Y.obj n) : ∃ t, i.to.app t = x := ⟨i.inv.app x,i.right _⟩

theorem trivial : TrivialFibration i.to :=
  TrivialFibration.of_bijective i.one i.onto

include i in
theorem truncated (k : Truncated Y) : Truncated X :=
  TrivialFibration.truncated (p := i.to.thenMap Y.quotient)
    (fun j => TrivialFibration.seq i.trivial k j)

theorem components_left (t) : i.inv.components (i.to.components t) = t :=
  Quotient.inductionOn t fun x => congrArg X.cls (i.left x)

theorem components_right (t) : i.to.components (i.inv.components t) = t :=
  i.symm.components_left t

theorem components_one : Function.Injective i.to.components :=
  fun {x y} e => (i.components_left x).symm.trans
    ((congrArg i.inv.components e).trans (i.components_left y))

theorem components_onto (t) : ∃ x, i.to.components x = t :=
  ⟨_,i.components_right t⟩

end SimpIso

def Simp.constant (X : Simp) (x : X.obj 0) (n : Nat) : X.obj n := X.act (Arrow.drop n) x

theorem Simp.constant_natural (X : Simp) (x : X.obj 0) (u : Arrow m n) :
    X.act u (X.constant x n) = X.constant x m := X.comp u _ _

theorem Simp.constant_zero (X : Simp) (x : X.obj 0) : X.constant x 0 = x :=
  (congrArg (fun f => X.act f x) Arrow.zero).trans (X.ident x)

end WeakUnits.Pasting
