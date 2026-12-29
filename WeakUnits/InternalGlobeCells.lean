module
public import WeakUnits.IteratedEnrichment
public import WeakUnits.ThetaTower

@[expose] public section

/-! # Globular cells, their endpoints and their action under strict functors -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

/-- A family of cells read directly from a strict category. -/
structure Family (V : Cartesian) where
  obj : V.Obj → Type
  map : ∀ {X Y}, V.Hom X Y → obj X → obj Y
  ident : ∀ {X} (s : obj X), map (V.one X) s = s
  comp : ∀ {X Y Z} (f : V.Hom X Y) (g : V.Hom Y Z) (s : obj X),
    map (V.mul f g) s = map g (map f s)

def elements : Family sets where
  obj X := X
  map f := f
  ident _ := rfl
  comp _ _ _ := rfl

def objects (V : Cartesian) : Family (next V) where
  obj A := (show Enriched V from A).Obj
  map F := Functor.obj F
  ident _ := rfl
  comp _ _ _ := rfl

structure Slot (F : Family V) (A : Enriched V) where
  src : A.Obj
  dst : A.Obj
  term : F.obj (A.hom src dst)

def inside (F : Family V) : Family (next V) where
  obj A := Slot F A
  map G s := ⟨G.obj s.src,G.obj s.dst,F.map (G.hom _ _) s.term⟩
  ident s := congrArg (Slot.mk s.src s.dst) (F.ident s.term)
  comp f g s := congrArg (Slot.mk _ _) (F.comp (f.hom _ _) (g.hom _ _) s.term)

/-- At degree zero take objects. A positive-dimensional cell consists of
two objects and a cell one dimension lower between them. -/
def cells : (n : Nat) → Nat → Family (strict n)
  | 0, _ => elements
  | n+1, 0 => objects (strict n)
  | n+1, k+1 => inside (cells n k)

def side : (n k : Nat) → Bool → ∀ A : (strict n).Obj, (cells n (k+1)).obj A → (cells n k).obj A
  | 0, _, _, _, s => s
  | _+1, 0, b, _, s => if b then s.dst else s.src
  | n+1, k+1, b, _, s => ⟨s.src,s.dst,side n k b _ s.term⟩

end
end WeakUnits.StrictTower.Globes
