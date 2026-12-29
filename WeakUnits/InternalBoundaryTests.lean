module
public import WeakUnits.InternalFullSides

@[expose] public section

/-! # Parallelism and fullness in the cell and nerve descriptions -/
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

theorem equal_faces {P : Tests V n} {d : GlobeFaces (Support.thetaSystem n) x y}
    {bound : Bool → ∀ A, G.obj A → F.obj A} (R : FaceData P d F G bound)
    (e : Bool) (a b : G.obj X) :
    bound e X a = bound e X b ↔
      V.mul (P.on (d.face e)) (R.upper.name a) = V.mul (P.on (d.face e)) (R.upper.name b) := by
  have k (s : G.obj X) := (R.face e (R.upper.name s)).trans
    (congrArg (bound e X) (R.upper.right s))
  exact ⟨fun h => R.lower.inject ((k a).trans (h.trans (k b).symm)),
    fun h => (k a).symm.trans ((congrArg R.lower.read h).trans (k b))⟩

theorem old_name (k : Nat) (m : Three.Hom A B) (s : (cells 3 k).obj B) :
    Old k m s ↔
      ∃ u : Three.Hom (globe 3 k) A, Three.mul u m = (globular 3 k).name s :=
  (iff_of_eq (congrArg (Old k m) ((globular 3 k).read_name s).symm)).trans (old_iff _ _ _)

variable (D : Points O) (l : Three.Hom D.obj L) (m : Three.Hom L H)

theorem positive_iff (b : I → Bool → (cells 3 1).obj L) :
    Positive l b ↔ Computad.Positive D l (fun i e => (globular 3 1).name (b i e)) :=
  and_congr
    (forall_congr' fun i => forall_congr' fun e =>
      equal_faces Globes.first e (b i false) (b i true))
    (forall_congr' fun i => forall_congr' fun e => not_congr (old_name 1 l (b i e)))

theorem full_iff (s : (cells 3 2).obj H) :
    Full l m s ↔ Computad.Full D l m ((globular 3 2).name s) :=
  (iff_of_eq (congrArg (Full l m) ((globular 3 2).read_name s).symm)).trans (full D l m _)

theorem admissible_iff (c : J → Bool → (cells 3 2).obj H) :
    Admissible l m c ↔ Computad.Admissible D l m (fun i e => (globular 3 2).name (c i e)) :=
  and_congr
    (forall_congr' fun i => forall_congr' fun e =>
      equal_faces Globes.second e (c i false) (c i true))
    (forall_congr' fun i => forall_congr' fun e => full_iff D l m (c i e))

end Internal
end
end WeakUnits.StrictTower.Globes
