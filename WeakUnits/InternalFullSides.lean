module
public import WeakUnits.StrictTripleAction

@[expose] public section

/-! # Fullness expressed through horizontal composition in the strict category -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

open Rewriting.Computad
open StrictTower.Computad
open Rewriting.Computad.HorizontalScreen

variable {O E I J : Type} {A B C : Three.Obj}

namespace Internal
variable {L H T : Three.Obj}

def Old (k : Nat) (l : Three.Hom A B) (s : (cells 3 k).obj B) : Prop :=
  ∃ u, (cells 3 k).map l u = s

def Positive (l : Three.Hom A L) (b : I → Bool → (cells 3 1).obj L) :=
  (∀ i e, side 3 0 e L (b i false) = side 3 0 e L (b i true)) ∧
    ∀ i e, ¬ Old 1 l (b i e)

/-- Every middle factor already in the path skeleton is a vertex,
and the whole two-cell is not in the path skeleton. -/
def Full (l : Three.Hom A L) (m : Three.Hom L H) (s : (cells 3 2).obj H) : Prop :=
  (¬ Old 2 m s) ∧ ∀ r : Row H, r.total (pairs 2 1) = s →
    ∀ t, (cells 3 2).map m t = r.middle → Old 2 l t

def Admissible (l : Three.Hom A L) (m : Three.Hom L H) (c : J → Bool → (cells 3 2).obj H) :=
  (∀ i e, side 3 1 e H (c i false) = side 3 1 e H (c i true)) ∧
    ∀ i e, Full l m (c i e)

theorem old_iff (k : Nat) (l : Three.Hom A B) (s : Three.Hom (globe 3 k) B) :
    Old k l ((globular 3 k).read s) ↔
      ∃ u : Three.Hom (globe 3 k) A, Three.mul u l = s := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨(globular 3 k).name u,(globular 3 k).inj
      (((globular 3 k).post _ _).trans
        ((congrArg ((cells 3 k).map l) ((globular 3 k).read_name u)).trans h))⟩
  rintro ⟨u,e⟩
  exact ⟨(globular 3 k).read u,((globular 3 k).post _ _).symm.trans
    (congrArg (globular 3 k).read e)⟩

variable (D : Points O) (l : Three.Hom D.obj L) (m : Three.Hom L H)

theorem full (s : Cell disk₂ H) :
    Full l m ((globular 3 2).read s) ↔ Computad.Full D l m s := by
  refine and_congr (not_congr (old_iff 2 m s)) ⟨?_,?_⟩
  · intro h u e t k
    apply (old_iff 2 l t).mp
    refine h (factors u) ((total_product u).symm.trans
      (congrArg (globular 3 2).read e)) ((globular 3 2).read t) ?_
    exact ((globular 3 2).post t m).symm.trans
      ((congrArg (globular 3 2).read k).trans (middle_factor u))
  intro h r e t k
  have p : Three.mul (test.on row.total) (composeName r) = s := by
    apply (globular 3 2).inj
    erw [total_product, factors_name, e]
  have q : Three.mul ((globular 3 2).name t) m =
      Three.mul (test.on row.middle) (composeName r) := by
    apply (globular 3 2).inj
    erw [middle_factor, factors_name, Reading.post, Reading.read_name, k]
  have w := (old_iff 2 l _).mpr (h _ p _ q)
  erw [Reading.read_name] at w
  exact w

end Internal
end
end WeakUnits.StrictTower.Globes
