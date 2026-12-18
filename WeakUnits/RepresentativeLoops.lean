module
public import WeakUnits.RepresentativeObjects

@[expose] public section

/-! # Simultaneous representatives of all four unit classes in the displayed homs -/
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

include c

theorem outer₀ : U.D.select₀.RepresentsUnits U.D.good₁ (by decide) (T := fun _ => X)
    U.map₀ U.marks₀ :=
  represents (i := 0) (M := U.D.select₀) (G := U.D.good₁) (h := by decide)
    U.display₀ (U.targetComplete c).family U.D.select₁
    rfl U.mem₁ U.full₁ (r := U.model.rel1) U.marks₀ (U.detects₁ c)
    (fun a x t h => ⟨a,x,t,h,rfl⟩)

theorem outer₁ : U.D.select₁.RepresentsUnits U.D.good₂ (by decide)
    U.map₁ U.marks₁ :=
  represents (i := 1) (M := U.D.select₁) (G := U.D.good₂) (h := by decide)
    U.display₁ (U.targetComplete c).family.next U.D.select₂
    rfl U.mem₂ U.full₂ (r := U.model.rel2) U.marks₁ (U.detects₂ c)
    (fun a x t h => ⟨a,x,t,h,rfl⟩)

theorem outer₂ : U.D.select₂.RepresentsUnits U.D.good₃ (by decide)
    U.map₂ U.marks₂ :=
  represents (i := 2) (M := U.D.select₂) (G := U.D.good₃) (h := by decide)
    U.display₂ (U.targetComplete c).family.next.next U.D.select₃
    rfl U.mem₃ U.full₃ (r := U.model.rel3) U.marks₂ (U.detects₃ c)
    (fun a x t h => ⟨a,x,t,h,rfl⟩)

theorem outer₃ : U.D.select₃.RepresentsUnits U.D.good₄ (by decide)
    U.map₃ U.marks₃ :=
  represents (i := 3) (M := U.D.select₃) (G := U.D.good₄) (h := by decide)
    U.display₃ (U.targetComplete c).family.next.next.next U.select₄
    rfl U.mem₄ U.full₄ (r := U.model.equal4) U.marks₃ U.detects₄
    (fun a x t h => ⟨a,x,t,h,rfl⟩)
end
end Representative
end WeakUnits.Rewriting.Construction
