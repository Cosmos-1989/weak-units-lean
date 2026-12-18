module
public import WeakUnits.EntireDiagrams
public import WeakUnits.PushoutTest

@[expose] public section

/-! # The pushout product of a diagram map and a map of simplicial sets -/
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
variable (a : Transform X Y) (i : Map K L)

abbrev shape := Box.domain (asMor a) i
abbrev object := diagram (shape a i).diagram
abbrev incl : Transform (object a i) (Y.tensor L) := transform (shape a i).embed

theorem mono : SmallObject.Mono (incl a i) := (shape a i).monic

def side : Transform (X.tensor L) (object a i) where
  val x := ⟨fun t => ⟨((a.val x).app t.1,t.2),.inl ⟨_,rfl⟩⟩,fun u t =>
    Subtype.ext (Prod.ext ((a.val x).natural u t.1) rfl)⟩
  natural f t := Subtype.ext (Prod.ext (a.natural f t.1) rfl)

def edge : Transform (Y.tensor K) (object a i) where
  val _ := ⟨fun t => ⟨(t.1,i.app t.2),.inr ⟨_,rfl⟩⟩,fun u t =>
    Subtype.ext (Prod.ext rfl (i.natural u t.2))⟩
  natural _ _ := Subtype.ext rfl

theorem joint {u v : Transform (object a i) T}
    (l : (side a i).thenMap u = (side a i).thenMap v)
    (r : (edge a i).thenMap u = (edge a i).thenMap v) : u = v := by
  apply Transform.ext
  rintro x n ⟨⟨s,t⟩,⟨z,e⟩|⟨z,e⟩⟩
  · change (a.val x).app z = s at e
    subst s
    exact apply_eq l (x := x) (n := n) (z,t)
  change i.app z = t at e
  subst t
  exact apply_eq r (x := x) (n := n) (s,z)

theorem pushout (m : Mono a) (k : ∀ n, Function.Injective (@i.app n)) :
    Pushout (a.tensor K) (X.vary i) (edge a i) (side a i) := by
  refine ⟨rfl,?_,fun l r => joint a i r l⟩
  intro R u v e
  have d : Box.Matches (asMor a) i (asMor v) (asMor u) :=
    fun x {_} t s => apply_eq e.symm (x := x) (t,s)
  exact ⟨transform (Box.glued (a := asMor a) m k d),
    Transform.ext fun x _ t => (Box.piece (a := asMor a) m k d x).south t.1 t.2,
    Transform.ext fun x _ t => (Box.piece (a := asMor a) m k d x).west t.1 t.2⟩

end Frame
end
end Entire
end Positive
end WeakUnits.Theta
