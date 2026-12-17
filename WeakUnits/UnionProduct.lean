module
public import WeakUnits.VerticalProducts

@[expose] public section

/-! # Gluing simplicial maps along the two sides of a product -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Boxes

variable {i : Map A B} {j : Map X Y}
    {a : Map (times A Y) Z} {b : Map (times B X) Z}

def Pair (i : Map A B) (j : Map X Y) (a : Map (times A Y) Z) (b : Map (times B X) Z) :=
  ∀ {n} (x : A.obj n) (y : X.obj n), a.app (m := n) (x,j.app y) = b.app (m := n) (i.app x,y)

structure PastingOf (i : Map A B) (j : Map X Y) (a : Map (times A Y) Z) (b : Map (times B X) Z) where
  map : PartialMap (union i.range j.range) Z
  west : ∀ {n} (x : A.obj n) (y : Y.obj n), map.val (m := n) (i.app x,y) (.inl ⟨x,rfl⟩) = a.app (x,y)
  south : ∀ {n} (x : B.obj n) (y : X.obj n), map.val (m := n) (x,j.app y) (.inr ⟨y,rfl⟩) = b.app (x,y)

inductive At (i : Map A B) (j : Map X Y) (a : Map (times A Y) Z) (b : Map (times B X) Z) :
    ∀ {n}, (times B Y).obj n → Z.obj n → Prop where
  | west {n : Nat} (x : A.obj n) (y : Y.obj n) : At i j a b (n := n) (i.app x,y) (a.app (x,y))
  | south {n : Nat} (x : B.obj n) (y : X.obj n) : At i j a b (n := n) (x,j.app y) (b.app (x,y))

theorem nonempty (x : (times B Y).obj n) (g : (union i.range j.range).has x) :
    ∃ z, At i j a b x z := by
  obtain ⟨x,y⟩ := x
  rcases g with ⟨t,e⟩|⟨t,e⟩
  · change i.app t = x at e
    subst x
    exact ⟨_,.west _ _⟩
  change j.app t = y at e
  subst y
  exact ⟨_,.south _ _⟩

end Boxes
end WeakUnits.Pasting
