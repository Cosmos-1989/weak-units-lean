module
public import WeakUnits.IntrinsicTrees
public import WeakUnits.GlobeDensity

@[expose] public section

/-! # Rectangular and inert indices from the tree coordinates -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject)
noncomputable section
variable {n : Nat}
/-- Build the arrows of the two sites and the rectangular restriction
in a single recursion. In particular the arrows on the rectangle side
are coordinatewise injective simplex maps. -/
structure Grid (n : Nat) where
  ambient : Wide (theta n)
  axes : Wide (product n)
  row : Index axes ambient

namespace Grid

def point : Grid 0 :=
  ⟨Wide.all _,Wide.all _,⟨⟨fun _ => (),fun _ => (),fun _ => rfl,fun _ _ => rfl⟩,fun _ => trivial⟩⟩

def up (G : Grid n) : Grid (n+1) := ⟨G.ambient.step,inj G.axes,next G.row⟩

def standard : (n : Nat) → Grid n := Nat.rec point (fun _ Q => Q.up)

theorem standard_eq (n : Nat) : standard n = ⟨site n,Rect.axes n,Rect.rho n⟩ := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg up h

/-- The equations fix the whole subcategory on globes and all maps
between them, and require the two index maps to land in the pure site. -/
structure Faces (G : Grid n) where
  maps : Wide (theta n)
  intervals : ∀ {x y} (f : (theta n).hom x y), maps.has f ↔ inert n f
  inc : ∀ {x y} {f : (theta n).hom x y}, maps.has f → G.ambient.has f
  balls : Subsite maps
  objects : ∀ x, balls.mem x ↔ globe n x
  disks : ∀ x, balls.mem x → Pure n x
  rows : ∀ t, Pure n (G.row.obj t)

def canonical (n : Nat) : Faces (n := n) ⟨site n,Rect.axes n,Rect.rho n⟩ where
  maps := Augmented.inside (Support.thetaSystem n)
  intervals f := (inert_iff _ f).symm
  inc := inert_mem n _
  balls := (Globes.levels n).disks
  objects x := (globe_iff n x).symm
  disks := Rect.pure_globe n
  rows := Rect.pure n

end Grid

end
end WeakUnits.Theta.Positive.PureSite.Direct
