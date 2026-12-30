module
public import WeakUnits.StrictParallelPairs

@[expose] public section

/-! # Realizing strict Segal set diagrams in iterated cartesian enrichment -/
namespace WeakUnits.StrictTower.Globes.Boundary
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {B B' : (strict 3).Obj} {A A' : (strict 4).Obj}

variable {n : Nat} {K L M : SetPre (theta n)}

structure Realized (K : SetPre (theta n)) where
  obj : (strict n).Obj
  iso : SetIso K (N (n := n) obj)

def realize (K : SetPre (theta n)) (h : StrictSegal (Support.thetaSystem n) K) : Realized K :=
  ⟨((recognition K).mp h).choose,Classical.choice ((recognition K).mp h).choose_spec⟩

namespace Realized
variable (X : Realized K) (Y : Realized L) (Z : Realized M)

def eval (j : Nat) (v : K.obj (disk n j)) : (cells n j).obj X.obj :=
  (globular n j).read (X.iso.to.app v)

def extract (j : Nat) (v : (cells n j).obj X.obj) : K.obj (disk n j) :=
  X.iso.inv.app ((globular n j).name v)

theorem eval_extract (j : Nat) (v : (cells n j).obj X.obj) : X.eval j (X.extract j v) = v := by
  erw [eval,extract,X.iso.right,Reading.read_name]

theorem extract_eval (j : Nat) (v : K.obj (disk n j)) : X.extract j (X.eval j v) = v := by
  erw [eval,extract,Reading.name_read,X.iso.left]

theorem eval_inj (j : Nat) : Function.Injective (X.eval j) :=
  Function.LeftInverse.injective (X.extract_eval j)

theorem eval_side (j : Nat) (e : Bool) (b : K.obj (disk n (j+1))) :
    side n j e X.obj (X.eval (j+1) b) = X.eval j (K.res (face n j e) b) := by
  unfold eval
  rw [X.iso.to.natural]
  exact (side_read n j e _).symm

def transport (f : NatMap K L) := (X.iso.inv.seq f).seq Y.iso.to

def map (f : NatMap K L) : (strict n).Hom X.obj Y.obj :=
  ((density n).full (X.transport Y f)).choose

theorem map_eq (f : NatMap K L) :
    (shapes n).map (X.map Y f) = X.transport Y f :=
  ((density n).full (X.transport Y f)).choose_spec

theorem map_at (f : NatMap K L) {x : (theta n).Obj} (b : K.obj x) :
    (strict n).mul (X.iso.to.app b) (X.map Y f) = Y.iso.to.app (f.app b) :=
  (congrArg (fun p => NatMap.app p (X.iso.to.app b)) (X.map_eq Y f)).trans
    (congrArg (f.seq Y.iso.to).app (X.iso.left _))

theorem map_eval (f : NatMap K L) (j : Nat) (b : K.obj (disk n j)) :
    (cells n j).map (X.map Y f) (X.eval j b) = Y.eval j (f.app b) :=
  ((globular n j).post _ _).symm.trans
    (congrArg (globular n j).read (X.map_at Y f b))

theorem map_id : X.map X (SetIso.refl K).to = (strict n).one X.obj := by
  apply (density n).faithful
  rw [X.map_eq]
  exact NatMap.ext fun s => (X.iso.right s).trans ((strict n).right _).symm

theorem map_seq (f : NatMap K L) (g : NatMap L M) :
    (strict n).mul (X.map Y f) (Y.map Z g) = X.map Z (f.seq g) := by
  apply (density n).faithful
  rw [← Tests.map_mul,X.map_eq,Y.map_eq,X.map_eq]
  exact NatMap.ext fun s => congrArg (g.seq Z.iso.to).app (Y.iso.left _)

end Realized

end
end WeakUnits.StrictTower.Globes.Boundary
