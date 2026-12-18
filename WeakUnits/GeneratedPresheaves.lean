module
public import WeakUnits.EntireDiagrams

@[expose] public section

/-! # Small presentations by simultaneous shape and simplex generators -/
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

namespace Generated
variable {I : Type}

structure SortAt (C : Cat) where
  shape : C.Obj
  dim : Nat

structure Term (S : I → SortAt C) (x : C.Obj) (n : Nat) where
  letter : I
  leg : C.hom x (S letter).shape
  index : Arrow n (S letter).dim

variable {S : I → SortAt C}
namespace Term

def vert (u : Arrow m n) (t : Term S x n) : Term S x m :=
  ⟨t.letter,t.leg,u.comp t.index⟩

def pre (f : C.hom x y) (t : Term S y n) : Term S x n :=
  ⟨t.letter,C.mul f t.leg,t.index⟩

end Term

structure Presentation (C : Cat) (I : Type) where
  sorts : I → SortAt C
  eqn : ∀ (x : C.Obj) (n : Nat), Term sorts x n → Term sorts x n → Prop
  move : ∀ {x m n} (u : Arrow m n) {s t}, eqn x n s t → eqn x m (s.vert u) (t.vert u)
  shift : ∀ {x y n} (f : C.hom x y) {s t}, eqn y n s t → eqn x n (s.pre f) (t.pre f)

namespace Presentation
variable (P : Presentation C I)

abbrev cell (x : C.Obj) (n : Nat) := Quot (P.eqn x n)

def vert (u : Arrow m n) : P.cell x n → P.cell x m :=
  Quot.lift (fun t => Quot.mk _ (t.vert u)) (fun _ _ h => Quot.sound (P.move u h))

def pre (f : C.hom x y) : P.cell y n → P.cell x n :=
  Quot.lift (fun t => Quot.mk _ (t.pre f)) (fun _ _ h => Quot.sound (P.shift f h))

def obj : Pre C where
  obj x :=
    { obj := P.cell x
      act := P.vert
      ident := fun t => Quot.inductionOn t fun _ => rfl
      comp := fun _ _ t => Quot.inductionOn t fun _ => rfl }
  act f := ⟨P.pre f,fun _ t => Quot.inductionOn t fun _ => rfl⟩
  ident := by
    intro x n t
    refine Quot.inductionOn t ?_
    intro v
    exact congrArg (fun g => Quot.mk (P.eqn x n) ⟨v.letter,g,v.index⟩) (C.left v.leg)
  comp := by
    intro x y z n f g t
    refine Quot.inductionOn t ?_
    intro v
    exact congrArg (fun h => Quot.mk (P.eqn x n) ⟨v.letter,h,v.index⟩) (C.assoc f g v.leg).symm

end Presentation

structure Request (X : Pre C) where
  shape : C.Obj
  dim : Nat
  val : (X.obj shape).obj dim

def Hit (a : Transform X Y) (t : Request Y) := ∃ v, (a.val _).app v = t.val

variable (q : I → Request X)
def sorts (i : I) : SortAt C := ⟨(q i).shape,(q i).dim⟩

def eval (t : Term (sorts q) x n) : (X.obj x).obj n :=
  (X.act t.leg).app ((X.obj _).act t.index (q t.letter).val)

theorem vertical (u : Arrow m n) (t : Term (sorts q) x n) :
    eval q (t.vert u) = (X.obj x).act u (eval q t) :=
  (congrArg (X.act t.leg).app ((X.obj _).comp u t.index _).symm).trans
    ((X.act t.leg).natural u _)

theorem horizontal (f : C.hom x y) (t : Term (sorts q) y n) :
    eval q (t.pre f) = (X.act f).app (eval q t) := (X.comp f t.leg _).symm

def image : Presentation C I where
  sorts := sorts q
  eqn _ _ t s := eval q t = eval q s
  move := fun {_ _ _} u {s t} e => (vertical q u s).trans
    ((congrArg ((X.obj _).act u) e).trans (vertical q u t).symm)
  shift := fun {_ _ _} f {s t} e => (horizontal q f s).trans
    ((congrArg (X.act f).app e).trans (horizontal q f t).symm)

def embed : Transform (image q).obj X where
  val _ := ⟨Quot.lift (eval q) (fun _ _ e => e),fun u t => Quot.inductionOn t (vertical q u)⟩
  natural f t := Quot.inductionOn t (horizontal q f)

theorem mono : Mono (embed q) := by
  intro x n a b
  refine Quot.inductionOn a ?_
  intro t
  exact Quot.inductionOn b fun s h => Quot.sound h

theorem hit (i : I) : Hit (embed q) (q i) :=
  ⟨Quot.mk ((image q).eqn _ _) ⟨i,C.unit _,Arrow.ident _⟩,
    (X.ident _).trans ((X.obj _).ident (q i).val)⟩

end Generated

end
end Entire
end Positive
end WeakUnits.Theta
