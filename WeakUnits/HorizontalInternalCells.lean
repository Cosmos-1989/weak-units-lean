module
public import WeakUnits.PairInternalCells

@[expose] public section

/-! # Horizontal composition of internal cells and products of three terms -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

variable {A : Enriched V} {a b c d : A.Obj}

/-- Apply the internal family to the enriched composition map. -/
def horizontal (p : Pairing F) (s : F.obj (A.hom a b)) (t : F.obj (A.hom b c)) :
    F.obj (A.hom a c) := F.map (A.compose a b c) (p.pair s t)

theorem read_mul (R : Reading D x F) (p : Pairing F)
    (f : V.Hom (D.shape x) (A.hom a b)) (g : V.Hom (D.shape x) (A.hom b c)) :
    R.read (A.mul f g) = horizontal p (R.read f) (R.read g) :=
  (R.post _ _).trans (congrArg (F.map _) (read_pair R p _ _))

theorem name_mul (R : Reading D x F) (p : Pairing F)
    (s : F.obj (A.hom a b)) (t : F.obj (A.hom b c)) :
    R.name (horizontal p s t) = A.mul (R.name s) (R.name t) := by
  unfold horizontal
  rw [R.natural_name, name_pair R]
  rfl

theorem horizontal_assoc (R : Reading D x F) (p : Pairing F)
    (s : F.obj (A.hom a b)) (t : F.obj (A.hom b c)) (u : F.obj (A.hom c d)) :
    horizontal p (horizontal p s t) u = horizontal p s (horizontal p t u) := by
  have e := congrArg R.read (A.assoc (R.name s) (R.name t) (R.name u))
  rwa [read_mul R p,read_mul R p,read_mul R p,read_mul R p,
    R.read_name,R.read_name,R.read_name] at e

structure Triple (F : Family V) (A : Enriched V) where
  w : A.Obj
  x : A.Obj
  y : A.Obj
  z : A.Obj
  first : F.obj (A.hom w x)
  second : F.obj (A.hom x y)
  third : F.obj (A.hom y z)

namespace Triple
variable (t : Triple F A)

def middle : Slot F A := ⟨t.x,t.y,t.second⟩

def total (p : Pairing F) : Slot F A :=
  ⟨t.w,t.z,horizontal p t.first (horizontal p t.second t.third)⟩

end Triple

end
end WeakUnits.StrictTower.Globes
