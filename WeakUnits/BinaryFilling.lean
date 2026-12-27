module
public import WeakUnits.BinaryGlobes

@[expose] public section

/-! # Binary comparison by lifting relative paths on the two input globes -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
variable {a b : (siteCat n).Obj} (i : Fin n)
variable {Y : Pre (siteCat n)} {m : Nat}

open Pasting.Arc (atEnd Joins Rel)

variable {g : (space (basePart i) Y).obj 1} {v w : (Y.obj (pos i)).obj 0}
    (l : (down i Y).app v = atEnd g 0) (r : (down i Y).app w = atEnd g 1)
include l r

theorem ends_match (s : (siteCat n).hom (peak n) (pos i)) :
    (border (n := n) Y).app ((Y.act s).app v) = atEnd ((along i Y s).app g) 0 ∧
    (border (n := n) Y).app ((Y.act s).app w) = atEnd ((along i Y s).app g) 1 :=
  ⟨(face_square i s v).trans (congrArg (along i Y s).app l),
    (face_square i s w).trans (congrArg (along i Y s).app r)⟩

theorem multiply (k : SegalFibrant (system n) Y)
    (h : ∀ j, compares i g v w (port i j).val) : compares i g v w (product i) := by
  apply (compares_iff i g v w _).mpr
  refine binary_path k ?_ ((compares_iff i g v w _).mp (h 0)) ((compares_iff i g v w _).mp (h 1))
  intro a f e j
  have b : j = 0 ∨ j = 1 := by omega
  rcases b with rfl|rfl
  · exact (Site.Label.at_eq l f ((bound n).source _ e)).symm
  exact (Site.Label.at_eq r f ((bound n).source _ e)).symm

end Binary

end
end WeakUnits.Theta.Positive.PureSite
