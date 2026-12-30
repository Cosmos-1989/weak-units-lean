module
public import WeakUnits.RowModelSumMotion

@[expose] public section

/-! # The inclusions of disjoint strict models reflect every unit mark -/
namespace WeakUnits.Cells.Native.Union.Real
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
open Recognition (Fixed side)
noncomputable section
variable {n : Nat} {I : Type} (F : I → Model n)
variable (i : I)
theorem fixed_in_component (D : Disks.Pair n) (x : Raw.Shapes D.high (terms F i))
    (h : Fixed D (label F PUnit.unit) (Raw.combine (terms F) D.high ⟨i,x⟩)) :
    Fixed D ((terms F i).label PUnit.unit) x := by
  let u (j : Bool) := side (M := (terms F i).system) (a := PUnit.unit) D x j
  obtain ⟨y,e,t⟩ := h
  have s (j) : Raw.combine (terms F) D.low ⟨i,u j⟩ = y :=
    ((Raw.ι (terms F) i).onNerve.natural (D.faces.face j)
      (inert_mem n _ (D.faces.embedded j)) (a := PUnit.unit) x).trans (e j)
  refine ⟨u false,?_,?_⟩
  · intro j
    exact eq_of_heq (Sigma.mk.inj
      (Raw.inj (terms F) D.low ((s j).trans (s false).symm))).2
  · rw [← s false] at t
    erw [same_name F i,same_name F i] at t
    exact motion D.faces.face D.down i _ _ t

theorem reflects (k : Fin n) (x : Raw.Shapes ((globes n).upper k) (terms F i)) :
    ((union F).marks PUnit.unit).has k (Raw.combine (terms F) _ ⟨i,x⟩) ↔
      ((terms F i).marks PUnit.unit).has k x := by
  refine ⟨fun z => ?_,(marked F i) PUnit.unit k x⟩
  exact ((Tower.Tensor.original (F i).property).marks _ k x).mpr
    (fixed_in_component F i (Disks.pair n k) x (((recognized F).marks _ k _).mp z))

end
end WeakUnits.Cells.Native.Union.Real
