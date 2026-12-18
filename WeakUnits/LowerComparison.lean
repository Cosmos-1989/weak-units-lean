module
public import WeakUnits.SelectedComparison

@[expose] public section

/-! # Surjectivity on every parallel boundary in the three lower directions -/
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

theorem full₁ : U.D.select₀.Full U.D.good₁ (by decide) U.D.select₁ U.val₀ U.mem₁ (E₀ X) := by
  intro a x y f l r
  have e := U.covers.edges ⟨a,x,y⟩ f (by
    intro e
    cases e
    · rw [face₁_false]
      exact l.trans (U.point_value x)
    rw [face₁_true]
    exact r.trans (U.point_value y))
  obtain ⟨t,b⟩ := e
  exact ⟨t,Pasting.Arc.Rel.of_eq ((U.edge_value t).trans b)⟩

def cmp₁ : Outer.Comparison (W := site 3) (X := X) (E₀ X)
    U.model.one 0 rfl :=
  U.D.select₀.compare U.D.good₁ (by decide) U.D.select₁ U.val₀ U.mem₁ _ rfl U.full₁

theorem full₂ : U.D.select₁.Full U.D.good₂ (by decide) U.D.select₂ U.val₁ U.mem₂ (E₁ X) := by
  intro a x y f l r
  have e := U.covers.diagrams ⟨a,x,y⟩ f (by
    intro e
    cases e
    · rw [face₂_false]
      exact l.trans (U.edge_value x)
    rw [face₂_true]
    exact r.trans (U.edge_value y))
  obtain ⟨t,b⟩ := e
  exact ⟨t,Pasting.Arc.Rel.of_eq ((U.diagram_value t).trans b)⟩

def cmp₂ : Outer.Comparison (W := site 2) (X := (T₁ X)) (E₁ X)
    U.model.two 1 rfl :=
  U.D.select₁.compare U.D.good₂ (by decide) U.D.select₂ U.val₁ U.mem₂ _ rfl U.full₂

theorem full₃ : U.D.select₂.Full U.D.good₃ (by decide) U.D.select₃ U.val₂ U.mem₃ (E₂ X) := by
  intro a x y f l r
  have e := U.covers.changes ⟨a,x,y⟩ f (by
    intro e
    cases e
    · rw [face₃_false]
      exact l.trans (U.diagram_value x)
    rw [face₃_true]
    exact r.trans (U.diagram_value y))
  obtain ⟨t,b⟩ := e
  exact ⟨t,Pasting.Arc.Rel.of_eq ((U.change_value t).trans b)⟩

def cmp₃ : Outer.Comparison (W := site 1) (X := (T₂ X)) (E₂ X)
    U.model.three 2 rfl :=
  U.D.select₂.compare U.D.good₃ (by decide) U.D.select₃ U.val₂ U.mem₃ _ rfl U.full₃

end
end Representative
end WeakUnits.Rewriting.Construction
