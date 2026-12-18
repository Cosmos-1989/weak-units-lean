module
public import WeakUnits.DisplayedStep
public import WeakUnits.RepresentativeZigzag

@[expose] public section

/-! # Marked displays in each dimension of the chosen strict representative -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Theta.Disks (globes)
open Outer (CompleteSegal)
open Family.Mark (ValueTest step_display represents)
variable (c : Outer.Rezk X)

abbrev map₀ (_ : Unit) :
    Mor (U.D.good₀.diagrams ()) (Theta.Positive.restrict (site 4) X) := U.labelling

abbrev marks₀ (_ : Unit) : Marking (globes 4) (U.D.good₀.diagrams ()) := U.marks

def display₀ : Family.Display (E₀ X) U.val₀ (T := fun _ => X) U.map₀ where
  proj _ := Transform.id X
  full _ _ := ⟨fun _ _ _ h => h,fun _ t _ => ⟨t,rfl⟩⟩
  agree _ _ _ := rfl

abbrev map₁ := U.D.select₀.nextMap U.D.good₁ (by decide) U.val₀
abbrev marks₁ := U.D.select₀.nextMarks U.D.good₁ (by decide) U.marks₀
abbrev display₁ := U.D.select₀.displayed U.D.good₁ (by decide) U.val₀ (E₀ X)

abbrev map₂ := U.D.select₁.nextMap U.D.good₂ (by decide) U.val₁
abbrev marks₂ := U.D.select₁.nextMarks U.D.good₂ (by decide) U.marks₁
abbrev display₂ := U.D.select₁.displayed U.D.good₂ (by decide) U.val₁ (E₁ X)

abbrev map₃ := U.D.select₂.nextMap U.D.good₃ (by decide) U.val₂
abbrev marks₃ := U.D.select₂.nextMarks U.D.good₃ (by decide) U.marks₂
abbrev display₃ := U.D.select₂.displayed U.D.good₃ (by decide) U.val₂ (E₂ X)

abbrev map₄ := U.D.select₃.nextMap U.D.good₄ (by decide) U.val₃
abbrev marks₄ := U.D.select₃.nextMarks U.D.good₄ (by decide) U.marks₃
abbrev display₄ := U.D.select₃.displayed U.D.good₄ (by decide) U.val₃ (E₃ X)

theorem valid₀ (c : Outer.Rezk X) : ValueTest U.val₀ U.marks₀ :=
  fun _ _ _ k => U.marked c _ _ k

theorem valid₁ (c : Outer.Rezk X) : ValueTest U.val₁ U.marks₁ :=
  Mark.valueTest_next (M := U.D.select₀) (G := U.D.good₁) (h := by decide) U.marks₀ (U.valid₀ c)

theorem valid₂ (c : Outer.Rezk X) : ValueTest U.val₂ U.marks₂ :=
  Mark.valueTest_next (M := U.D.select₁) (G := U.D.good₂) (h := by decide) U.marks₁ (U.valid₁ c)

theorem valid₃ (c : Outer.Rezk X) : ValueTest U.val₃ U.marks₃ :=
  Mark.valueTest_next (M := U.D.select₂) (G := U.D.good₃) (h := by decide) U.marks₂ (U.valid₂ c)
end
end Representative
end WeakUnits.Rewriting.Construction
