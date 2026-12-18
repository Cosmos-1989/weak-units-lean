module
public import WeakUnits.RepresentativeDisplays

@[expose] public section

/-! # Coverage of all vertices of the four successive displayed targets -/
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

theorem points₀ : U.D.select₀.HasPoints U.D.good₁ (by decide) (T := fun _ => X) U.map₀ := by
  intro a x
  obtain ⟨v,e⟩ := U.covers.objects x
  exact ⟨v,(U.point_value v).trans e⟩

theorem points₁ : U.D.select₁.HasPoints U.D.good₂ (by decide) U.map₁ := by
  apply U.D.select₀.lower_points (by decide) U.D.select₁ U.D.good₂ (by decide) U.val₀
  intro a x y f l r
  obtain ⟨t,e⟩ := U.covers.edges ⟨a,x,y⟩ f (by
    intro e
    cases e
    · rw [face₁_false]
      exact l.trans (U.point_value x)
    rw [face₁_true]
    exact r.trans (U.point_value y))
  exact ⟨t,(U.edge_value t).trans e⟩

theorem points₂ : U.D.select₂.HasPoints U.D.good₃ (by decide) U.map₂ := by
  apply U.D.select₁.lower_points (by decide) U.D.select₂ U.D.good₃ (by decide) U.val₁
  intro a x y f l r
  obtain ⟨t,e⟩ := U.covers.diagrams ⟨a,x,y⟩ f (by
    intro e
    cases e
    · rw [face₂_false]
      exact l.trans (U.edge_value x)
    rw [face₂_true]
    exact r.trans (U.edge_value y))
  exact ⟨t,(U.diagram_value t).trans e⟩

theorem points₃ : U.D.select₃.HasPoints U.D.good₄ (by decide) U.map₃ := by
  apply U.D.select₂.lower_points (by decide) U.D.select₃ U.D.good₄ (by decide) U.val₂
  intro a x y f l r
  obtain ⟨t,e⟩ := U.covers.changes ⟨a,x,y⟩ f (by
    intro e
    cases e
    · rw [face₃_false]
      exact l.trans (U.diagram_value x)
    rw [face₃_true]
    exact r.trans (U.diagram_value y))
  exact ⟨t,(U.change_value t).trans e⟩
end
end Representative
end WeakUnits.Rewriting.Construction
