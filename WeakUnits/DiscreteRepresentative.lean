module
public import WeakUnits.InnerReduction
public import WeakUnits.DiscreteObjects
public import WeakUnits.RepresentativeZigzag

@[expose] public section

/-! # The chosen representative covers every outer unit after change of objects -/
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

open Unital.Change (all obj forget no_choice all_local)
open Outer (ob arr one dom cod)

abbrev discreteLabel : Mor U.grids.discrete
    (Theta.Positive.restrict (site 4) (obj (all (C := theta 3) X))) :=
  Unital.Change.lifted (R := site 3) (G := U.grids) U.labelling

theorem covers_units (c : Outer.Rezk X) : Row.CoversUnits U.marks U.discreteLabel := by
  intro x
  let t : U.model.O := x.val
  have e := U.covers.edges ⟨(),t,t⟩ ((Outer.one X).app t) (by
    intro b
    cases b
    · rw [face₁_false]
      exact Outer.dom_one _
    rw [face₁_true]
    exact Outer.cod_one _)
  obtain ⟨v,g⟩ := e
  have d : U.cmp₁.UnitAt t v := Pasting.Arc.Rel.of_eq
    (((U.edge_value v).trans g).trans (congrArg (Outer.one X).app (U.point_value t).symm))
  have h := (U.cmp₁.acts (U.reg₀ c).binary (U.detects₁ c) t v).mpr d
  refine ⟨U.j₁ v,⟨(),t,v,h,rfl⟩,?_⟩
  exact congrArg (arr (obj (all X))).cls (no_choice ((U.edge_value v).trans g))

def Inner : Prop := ∀ T : Pre (theta 4), Outer.CompleteSegal T →
  Row.InnerEquivalences U.discreteLabel T ∧ Row.InnerTests U.marks U.discreteLabel T

theorem recognized (c : Outer.Rezk X) (s : U.Inner) : U.Universal c :=
  Row.recognition U.marks U.discreteLabel (forget (all X)) (U.marked c)
    (U.covers_units c) (all_local U.fibrant) s

theorem recognizes_both (c : Outer.Rezk X) (s : U.Inner) :
    Realization.Pointwise (U.compare c) ∧ Realization.Pointwise (U.rightLeg c) :=
  ⟨(U.comparison_iff c).mpr (U.recognized c s),(U.right_test c).mpr (U.recognized c s)⟩
end
end Representative
end WeakUnits.Rewriting.Construction
