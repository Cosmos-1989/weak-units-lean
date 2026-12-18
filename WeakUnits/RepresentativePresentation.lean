module
public import WeakUnits.RepresentativeLoops

@[expose] public section

/-! # The marked mapping property of the selected strict representative in all four dimensions -/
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

theorem stable₄ : Assembly.stable U.marks₄ U.map₄ :=
  Assembly.zero _ _ U.last_weak (fun _ _ => Pasting.discrete_kan _)
    (fun a _ => object_kan (U.last_target a c).fibrant.injective _)

theorem stable₃ : Assembly.stable U.marks₃ U.map₃ :=
  step_display (M := U.D.select₃) (G := U.D.good₄) (h := by decide)
    U.display₃ (U.targetComplete c).family.next.next.next U.marks₃ (U.valid₃ c)
    (fun a => (U.complete_homs c).2.2.1 _ a.src a.tgt)
    U.points₃ (U.outer₃ c) (U.stable₄ c)

theorem stable₂ : Assembly.stable U.marks₂ U.map₂ :=
  step_display (M := U.D.select₂) (G := U.D.good₃) (h := by decide)
    U.display₂ (U.targetComplete c).family.next.next U.marks₂ (U.valid₂ c)
    (fun a => (U.complete_homs c).2.1 _ a.src a.tgt)
    U.points₂ (U.outer₂ c) (U.stable₃ c)

theorem stable₁ : Assembly.stable U.marks₁ U.map₁ :=
  step_display (M := U.D.select₁) (G := U.D.good₂) (h := by decide)
    U.display₁ (U.targetComplete c).family.next U.marks₁ (U.valid₁ c)
    (fun a => (U.complete_homs c).1 _ a.src a.tgt)
    U.points₁ (U.outer₁ c) (U.stable₂ c)

theorem stable₀ : Assembly.stable (Y := fun _ => X) U.marks₀ U.map₀ :=
  step_display (M := U.D.select₀) (G := U.D.good₁) (h := by decide)
    U.display₀ (U.targetComplete c).family U.marks₀ (U.valid₀ c)
    (fun _ => U.targetComplete c)
    U.points₀ (U.outer₀ c) (U.stable₁ c)

theorem presents : U.Universal c :=
  (Assembly.once U.marks₀ (Y := fun _ => X) U.map₀ (U.stable₀ c) ()).choose_spec

theorem local_adjoint : Realization.Local (U.adjoint c) :=
  (U.exact_test c).mpr (U.presents c)
end
end Representative
end WeakUnits.Rewriting.Construction
