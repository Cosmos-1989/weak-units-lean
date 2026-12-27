module
public import WeakUnits.AllArmsPadding
public import WeakUnits.PaddingGrade

@[expose] public section

/-! # The all-arms measure in the relative induction of Section 11 -/

namespace WeakUnits.Cells.Plane
open Native Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address PathCode Ribbon
noncomputable section

namespace Comparison
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}

theorem grade_named (p : Alphabet.Word (two G)) :
    Paths.Arms.grade (widths E) (readDisk (name (widths E) p)) =
      Paths.Arms.grade (widths E) (readDisk p) := by
  have q := Paths.Arms.erase_cost (widths E) (readDisk (name (widths E) p))
  rw [← (erase G).disk,forget_name] at q
  rw [Paths.Arms.grade,Paths.Arms.grade,same_branches,same_area,q]

def Grading.arms (E : (objects O).Ends → Type) : Grading E where
  measure p := Paths.Arms.grade (widths E) (readDisk p)
  original p _ e := by
    have t := Paths.Arms.grade_factor (widths E) e
    rw [grade_named] at t
    exact t
  padded p h t := by
    obtain ⟨a,null,_,_,g,_,_,smaller⟩ := Paths.Arms.lemma_10_3 h t
    exact ⟨a.pivot.padding,null,g,smaller⟩

end Comparison

end
end WeakUnits.Cells.Plane
