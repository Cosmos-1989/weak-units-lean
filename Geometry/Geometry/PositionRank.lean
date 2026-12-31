module
public import Geometry.NumberedExtensions

@[expose] public section

/-! # The rank in the chosen linear extension is the literal position in the history -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook Steps3)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)
variable {l k : Steps3 P.syntax₃}

theorem position_at (h : P.Runs₃ a l) (i : Fin l.length) :
    (linearization P a h).val.symm (i.cast (numbered_length P a h).symm) = position P a h i := by
  apply (names _ _).injective
  have hi : i.val < (word (linearization P a h).val).length := by
    rw [numbered_word,List.length_map,List.length_finRange]
    exact i.isLt
  have hj : i.val < ((List.finRange l.length).map (P.name h)).length := by
    simpa only [List.length_map,List.length_finRange] using i.isLt
  have r := congrArg (fun s => s[i.val]?) (numbered_word P a h)
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at r
  simp only [word,List.getElem_ofFn,List.getElem_map,List.getElem_finRange,Option.some.injEq] at r
  exact r

theorem rank (h : P.Runs₃ a l) (i : Fin l.length) :
    (linearization P a h).val (position P a h i) = i.cast (numbered_length P a h).symm := by
  rw [← position_at,Equiv.apply_symm_apply]

theorem transported_rank (h : P.Runs₃ a l) (g : P.Runs₃ a k) (i : Fin l.length) :
    ((linearization P a g).val (position P a h i)).val = (P.rename h g i).val := by
  rw [← position_rename P a h g,rank]
  rfl

end
end WeakUnits.Geometry.Subdivision.StrictHistories
