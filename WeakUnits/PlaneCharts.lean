module
public import WeakUnits.StrictPlaneTest

@[expose] public section

/-! # Transport of free extensions between nerves of strict two-categories -/
namespace WeakUnits.StrictTower.Globes.Planes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Rewriting.Computad
noncomputable section
variable {A B : Two.Obj} {I : Type} {R : Rewriting.Rules}
    {Z : Rewriting.Three R} {D : Rewriting.Computad Z}

abbrev raised (K : SetPre (theta 2)) :=
  (K.pull (Reduction.top 2).r).pull (Reduction.top 3).r

structure Chart (K : SetPre (theta 2)) where
  obj : Two.Obj
  iso : SetIso K (N (n := 2) obj)

variable {K L : SetPre (theta 2)}

def chart (K : SetPre (theta 2)) (k : StrictSegal (Support.thetaSystem 2) K) : Chart K :=
  ⟨((recognition K).mp k).choose,Classical.choice ((recognition K).mp k).choose_spec⟩

namespace Chart
variable (X : Chart K) (Y : Chart L) (m : NatMap (raised K) (raised L))

def upIso : SetIso (raised K) (test.nerve X.obj) :=
  (X.iso.pull (Reduction.top 2).r).pull (Reduction.top 3).r

def change : NatMap (test.nerve X.obj) (test.nerve Y.obj) :=
  (X.upIso.inv.seq m).seq Y.upIso.to

def map : Two.Hom X.obj Y.obj := (full (X.change Y m)).choose

theorem natural {u : (theta 4).Obj} (x : (raised K).obj u) :
    Two.mul (X.upIso.to.app (x := u) x) (X.map Y m) = Y.upIso.to.app (m.app x) :=
  (congrArg (fun p => NatMap.app p (x := u) (X.upIso.to.app x))
    (full (X.change Y m)).choose_spec).trans (congrArg (m.seq Y.upIso.to).app (X.upIso.left _))

theorem adjoins {x y : (theta 4).Obj} {d : GlobeFaces (Support.thetaSystem 4) x y}
    {t : I → (raised L).obj y} {b : I → Bool → (raised K).obj x}
    (h : FreeExtension d m t b) :
    test.Adjoins d (X.map Y m) (fun i => Y.upIso.to.app (t i))
      (fun i e => X.upIso.to.app (b i e)) := by
  apply adjoin
  have f := ChangeModel.target Y.upIso
    (ChangeModel.domain X.upIso.symm (GlobularTest.free_iff.mpr h))
  rw [show test.map (X.map Y m) = X.change Y m from (full (X.change Y m)).choose_spec]
  exact f

def cell (j : Nat) (p : K.obj (disk 2 j)) : (cells 2 j).obj X.obj :=
  (globular 2 j).read (X.iso.to.app p)

def label (j : Nat) (p : (cells 2 j).obj X.obj) : K.obj (disk 2 j) :=
  X.iso.inv.app ((globular 2 j).name p)

theorem cell_label (j : Nat) (p : (cells 2 j).obj X.obj) : X.cell j (X.label j p) = p := by
  erw [label,cell,X.iso.right,Reading.read_name]

theorem label_cell (j : Nat) (p : K.obj (disk 2 j)) : X.label j (X.cell j p) = p := by
  erw [label,cell,Reading.name_read,X.iso.left]

theorem side_cell (j : Nat) (e : Bool) (p : K.obj (disk 2 (j+1))) :
    side 2 j e X.obj (X.cell (j+1) p) = X.cell j (K.res (face 2 j e) p) := by
  unfold cell
  rw [X.iso.to.natural]
  exact (side_read 2 j e _).symm

end Chart

end
end WeakUnits.StrictTower.Globes.Planes
