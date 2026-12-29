module
public import WeakUnits.PrincipalCells

@[expose] public section

/-! # Images of all four skeletons as principal strict arrows -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
noncomputable section
variable (P : Internal.Computad)

/-- A lower cell gives a principal arrow by using the total
composite of its own globe. -/
def principalCell (j : Nat) (a : (cells 3 j).obj P.T) : P.Arrow :=
  Three.mul ((description 3).principal (disk 3 j)) ((globular 3 j).name a)

def object (i : P.O) : P.Arrow :=
  P.principalCell 0 ((cells 3 0).map P.k ((cells 3 0).map P.m ((cells 3 0).map P.l (P.v i))))

def path (a : (cells 3 1).obj P.L) : P.Arrow :=
  P.principalCell 1 ((cells 3 1).map P.k ((cells 3 1).map P.m a))

def planeArrow (a : (cells 3 2).obj P.H) : P.Arrow :=
  P.principalCell 2 ((cells 3 2).map P.k a)

def volume (a : (cells 3 3).obj P.T) : P.Arrow :=
  P.principalCell 3 a

def edge (a : (cells 3 1).obj P.L) : P.partitions.Arrow₁ := (globular 3 1).name a
def box (a : (cells 3 2).obj P.H) : P.partitions.Arrow₂ := (globular 3 2).name a
def cube (a : (cells 3 3).obj P.T) : P.partitions.Arrow₃ := (globular 3 3).name a

theorem enter_object (i : P.O) : P.enter (P.object i) = P.partitions.ambient₀ i := by
  unfold object principalCell
  rw [Reading.natural_name,Reading.natural_name,Reading.natural_name,
    ← Discrete.vertex P.points]
  let f := P.partitions.l.seq (P.partitions.m.seq P.partitions.k)
  exact (P.total_enter disk₀ (f.app i)).symm.trans
    (ActiveEmbedding.total_eq (m := f) (x := disk₀) i)

theorem enter_path (a : (cells 3 1).obj P.L) :
    P.enter (P.path a) = P.partitions.ambient₁ (P.edge a) := by
  unfold path principalCell
  rw [Reading.natural_name,Reading.natural_name]
  exact (P.total_enter disk₁ (P.partitions.k.app (P.partitions.m.app (P.edge a)))).symm.trans
    (P.partitions.principal₁ _)

theorem enter_plane (a : (cells 3 2).obj P.H) :
    P.enter (P.planeArrow a) = P.partitions.ambient₂ (P.box a) := by
  unfold planeArrow principalCell
  rw [Reading.natural_name]
  exact (P.total_enter disk₂ (P.partitions.k.app (P.box a))).symm.trans
    (P.partitions.principal₂ _)

theorem enter_volume (a : (cells 3 3).obj P.T) :
    P.enter (P.volume a) = P.partitions.ambient₃ (P.cube a) :=
  (P.total_enter disk₃ (P.cube a)).symm.trans (P.partitions.principal₃ _)

theorem volume_name (a : (cells 3 3).obj P.T) :
    P.volume a = (globular 3 3).name a :=
  total_self (N := P.nerve) ((globular 3 3).name a)

def Generator (r : P.Arrow) : Prop :=
  (∃ i, P.path (P.t i) = r) ∨ (∃ i, P.planeArrow (P.s i) = r) ∨ (∃ i, P.volume (P.u i) = r)

theorem basic (r : P.Arrow) :
    P.partitions.basic (P.enter r) ↔ (∃ i, P.object i = r) ∨ P.Generator r :=
  or_congr (exists_congr fun i => iff_of_eq (congrArg (· = P.enter r) (P.enter_object i).symm))
    (or_congr (exists_congr fun i => iff_of_eq
      (congrArg (· = P.enter r) (P.enter_path (P.t i)).symm))
    (or_congr (exists_congr fun i => iff_of_eq
      (congrArg (· = P.enter r) (P.enter_plane (P.s i)).symm))
      (exists_congr fun i => iff_of_eq (congrArg (· = P.enter r) (P.enter_volume (P.u i)).symm))))

end
end WeakUnits.StrictTower.Globes.Internal.Computad
