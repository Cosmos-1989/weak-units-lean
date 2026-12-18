module
public import WeakUnits.RepresentativeLevels

@[expose] public section

/-! # The strict relations for all levels of a representation detect the required components -/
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

open Model (Level Data Valid MapOver)
open Family.Mark (fibres value_tip homSection_eq)

open Outer.Action (rel_iff)
include c

theorem sees₀ : U.level₀.Detects (fun _ => StrictMap.rel0 U.model) := by
  intro a x y
  apply (U.cmp₁.descend (U.reg₀ c) (U.detects₁ c) x y).trans
  refine ⟨fun h => h.components,fun e => ?_⟩
  have q : Components.Path (Outer.ob X).edges (U.cmp₁.point x) (U.cmp₁.point y) :=
    Quotient.exact e
  apply q.map id
  rintro _ _ ⟨u,rfl,rfl⟩
  exact ⟨u,rfl,rfl,(),rfl⟩

theorem sees₁ : U.level₁.Detects U.model.rel1 := by
  intro a x y
  refine (U.detects₁ c a x y).trans ?_
  apply Iff.trans _ (rel_iff (U.reg₀ c).arrows)
  rw [U.one_label x,U.one_label y]

theorem sees₂ : U.level₂.Detects U.model.rel2 := by
  intro a x y
  refine (U.detects₂ c a x y).trans ?_
  apply Iff.trans _ (rel_iff (U.reg₁ c).arrows)
  rw [U.two_label x,U.two_label y]

theorem sees₃ : U.level₃.Detects U.model.rel3 := by
  intro a x y
  refine (U.detects₃ c a x y).trans ?_
  apply Iff.trans _ (rel_iff (U.reg₂ c).arrows)
  rw [U.three_label x,U.three_label y]

theorem valid_levels : Valid (U.levels c) :=
  ⟨U.coherent c,fun _ => U.targetComplete c,
    fun a => (U.complete_homs c).1 _ a.src a.tgt,
    fun a => (U.complete_homs c).2.1 _ a.src a.tgt,
    fun a => (U.complete_homs c).2.2.1 _ a.src a.tgt,
    fun a => (U.complete_homs c).2.2.2 _ a.src a.tgt,
    U.points₀,U.points₁,U.points₂,U.points₃,
    U.sees₀ c,U.sees₁ c,U.sees₂ c,U.sees₃ c,
    fun a => (U.equivalent a).comp (.of_iso (U.lastIso a)),fun _ _ => rfl⟩
end
end Representative
end WeakUnits.Rewriting.Construction
