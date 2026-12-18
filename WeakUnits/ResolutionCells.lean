module
public import WeakUnits.EntireDiagrams
public import WeakUnits.PositiveComma

@[expose] public section

/-! # A projective resolution in first-arrow and last-simplex coordinates -/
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

namespace Resolution
open Ran
variable {z : C.Obj}
abbrev SpineC (C : Cat) (n : Nat) := Strand (Wide.all C) n

structure Cell (X : Pre C) (x : C.Obj) (n : Nat) where
  path : SpineC C n
  leg : C.hom x path.first
  simplex : (X.obj path.last).obj n

namespace Cell

def pull (u : Arrow m n) (a : Cell X x n) : Cell X x m :=
  ⟨a.path.res u,C.mul a.leg (a.path.front u).val,
    (X.act (a.path.rear u).val).app ((X.obj _).act u a.simplex)⟩

theorem eq {p : SpineC C n} {f g : C.hom x p.first} {t s : (X.obj p.last).obj n}
    (h : f = g) (k : t = s) :
    (⟨p,f,t⟩ : Cell X x n) = ⟨p,g,s⟩ := by subst g s; rfl

theorem unit (a : Cell X x n) : a.pull (Arrow.ident _) = a := by
  apply eq (p := a.path)
  · rw [a.path.front_id]; exact C.right _
  have e : (a.path.rear (Arrow.ident _)).val = C.unit _ :=
    congrArg (fun g : (Rect.params (Wide.all C)).Hom a.path.last a.path.last => g.val)
      (a.path.unit n (Nat.le_refl n))
  erw [e,(X.obj _).ident]
  exact X.ident _

theorem mul (u : Arrow k m) (v : Arrow m n) (a : Cell X x n) :
    (a.pull v).pull u = a.pull (u.comp v) := by
  apply eq (p := a.path.res (u.comp v))
  · exact (C.assoc _ _ _).trans
      (congrArg (C.mul a.leg) (congrArg Subtype.val (a.path.front_mul u v)))
  erw [← (X.act _).natural,(X.obj _).comp,X.comp]
  exact congrArg (fun g => (X.act g).app _) (congrArg Subtype.val (a.path.rear_mul u v))

def pre (f : C.hom x y) (a : Cell X y n) : Cell X x n :=
  ⟨a.path,C.mul f a.leg,a.simplex⟩

def post (f : Transform X Y) (a : Cell X x n) : Cell Y x n :=
  ⟨a.path,a.leg,(f.val _).app a.simplex⟩

theorem mono (f : Transform X Y) (h : Mono f) :
    Function.Injective (@post C X Y x n f) := by
  rintro ⟨p,u,s⟩ ⟨q,v,t⟩ e
  cases congrArg path e
  simp only [post,Cell.mk.injEq,heq_eq_eq,true_and] at e
  exact eq e.1 (h _ _ e.2)

end Cell

def resolve (X : Pre C) : Pre C where
  obj x := ⟨Cell X x,Cell.pull,Cell.unit,Cell.mul⟩
  act f := ⟨Cell.pre f,fun _ _ => Cell.eq (C.assoc _ _ _).symm rfl⟩
  ident a := Cell.eq (C.left a.leg) rfl
  comp f g a := Cell.eq (C.assoc f g a.leg).symm rfl

def lift (f : Transform X Y) : Transform (resolve X) (resolve Y) where
  val _ := ⟨Cell.post f, fun u a => Cell.eq rfl
    ((f.natural _ _).trans (congrArg (Y.act _).app ((f.val _).natural u a.simplex)))⟩
  natural _ _ := rfl

theorem monic {f : Transform X Y} (h : Mono f) : Mono (lift f) :=
  fun _ _ => Cell.mono _ h

end Resolution

end
end Entire
end Positive
end WeakUnits.Theta
