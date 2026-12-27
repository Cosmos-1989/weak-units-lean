module
public import WeakUnits.WideFunctors

@[expose] public section

/-! # The rectangular indexing functor from the product of injective simplex categories -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

namespace Rect
variable {D : Cat} {V : Wide D} {W : Wide C}

def delta (C : Cat) : Cat where
  Obj := Nat × C.Obj
  hom x y := Arrow x.1 y.1 × C.hom x.2 y.2
  unit _ := (Arrow.ident _,C.unit _)
  mul f g := (f.1.comp g.1,C.mul f.2 g.2)
  left f := Prod.ext rfl (C.left f.2)
  right f := Prod.ext rfl (C.right f.2)
  assoc f g h := Prod.ext rfl (C.assoc f.2 g.2 h.2)
  pt := (0,C.pt)
  last x := (Pasting.Graph.collapse x.1,C.last x.2)
  unique f := Prod.ext (Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.1.bound i h)) (C.unique f.2)

def inj (W : Wide C) : Wide (delta C) where
  has f := Increasing f.1 ∧ W.has f.2
  unit _ := ⟨Increasing.ident _,W.unit _⟩
  comp u v := ⟨u.1.comp v.1,W.comp u.2 v.2⟩

/-- The product of n copies of the simplex category, outer coordinate first. -/
def product : Nat → Cat :=
  Nat.rec base (fun _ C => delta C)

def axes : (n : Nat) → Wide (product n)
  | 0 => Wide.all _
  | n+1 => inj (axes n)

def block (m : Nat) (x : C.Obj) : Shape C := ⟨m,fun _ => x⟩

def uniform (f : Arrow m n) (a : C.hom x y) : Hom (block m x) (block n y) :=
  ⟨f,fun _ _ _ => a⟩

theorem block_unit (m : Nat) (x : C.Obj) :
    uniform (Arrow.ident m) (C.unit x) = unit (block m x) := by
  refine Hom.ext rfl ?_
  intro i j h _
  obtain rfl := cross_id h
  rfl

theorem block_mul (f : Arrow m n) (g : Arrow n k) (a : C.hom x y) (b : C.hom y z) :
    uniform (f.comp g) (C.mul a b) = mul (uniform f a) (uniform g b) := by
  refine Hom.ext rfl ?_
  intro i j _ h
  obtain ⟨l,u,v⟩ := split_cross (f := f) (g := g) h
  exact (component (uniform f a) (uniform g b) i l j u v h).symm

noncomputable def next (F : Index V W) : Index (inj V) W.step where
  obj t := block t.1 (F.obj t.2)
  map f := uniform f.1 (F.map f.2)
  ident t := by
    change uniform (Arrow.ident t.1) (F.map (D.unit t.2)) = _
    rw [F.ident]
    exact block_unit _ _
  comp f g := by
    change uniform (Arrow.comp f.1 g.1) (F.map (D.mul f.2 g.2)) = _
    rw [F.comp]
    exact block_mul _ _ _ _
  keep h := ⟨h.1,fun _ _ _ => F.keep h.2⟩

noncomputable def rho : (n : Nat) → Index (axes n) (site n)
  | 0 => ⟨⟨fun _ => (),fun _ => (),fun _ => rfl,fun _ _ => rfl⟩,fun _ => trivial⟩
  | n+1 => next (rho n)

end Rect
end Positive
end WeakUnits.Theta
