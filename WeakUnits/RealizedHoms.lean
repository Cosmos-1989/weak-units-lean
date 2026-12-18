module
public import WeakUnits.RepresentativeEquivalence
public import WeakUnits.RealizedPowers

@[expose] public section

/-! # The four sets of hom objects present their actual complete globular fibres -/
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

open Assembly (RealizedFamily)

def RealizedHoms :=
  RealizedFamily U.marks₁ U.map₁ ∧ RealizedFamily U.marks₂ U.map₂ ∧
  RealizedFamily U.marks₃ U.map₃ ∧ RealizedFamily U.marks₄ U.map₄

include c in
theorem realized_homs : U.RealizedHoms :=
  ⟨Assembly.realizes _ _ (U.stable₁ c) (fun a => (U.complete_homs c).1 _ a.src a.tgt),
   Assembly.realizes _ _ (U.stable₂ c) (fun a => (U.complete_homs c).2.1 _ a.src a.tgt),
   Assembly.realizes _ _ (U.stable₃ c) (fun a => (U.complete_homs c).2.2.1 _ a.src a.tgt),
   Assembly.realizes _ _ (U.stable₄ c) (fun a => (U.complete_homs c).2.2.2 _ a.src a.tgt)⟩
end
end Representative
end WeakUnits.Rewriting.Construction
