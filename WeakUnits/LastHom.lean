module
public import WeakUnits.RepresentativeHoms

@[expose] public section

/-! # Identifying the last hom presheaf with the prescribed four-cell fibre -/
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

open Outer.Action
open Pasting (SimpIso HEquiv)
variable (a : U.D.Frame)

abbrev lastTarget :=
  U.D.select₃.target U.D.good₄ (by decide) U.val₃ a.src a.tgt

abbrev lastSource := U.D.good₄.diagrams a

def lastMap : Mor (U.lastSource a) (Theta.Positive.restrict (site 0) (U.lastTarget a)) :=
  U.D.select₃.homLabel U.D.good₄ (by decide) U.val₃ a.src a.tgt

theorem left_endpoint : (U.boundary a).side false = U.cmp₃.label a.src :=
  (U.boundary_side a false).trans (U.change_value _).symm
theorem right_endpoint : (U.boundary a).side true = U.cmp₃.label a.tgt :=
  (U.boundary_side a true).trans (U.change_value _).symm

def lastIso : SimpIso (U.Fibre a) ((U.lastTarget a).obj (theta 0).pt) where
  to :=
    { app := fun t => ⟨t.val,
        (U.left_label t).trans (congrArg (fun x => (X.obj disk₃).constant x _) (U.left_endpoint a)),
        (U.right_label t).trans (congrArg (fun x => (X.obj disk₃).constant x _) (U.right_endpoint a))⟩
      natural := fun _ _ => Subtype.ext rfl }
  inv :=
    { app := fun t => ⟨t.val,by
        intro i
        cases i
        · rw [face₄_false,U.left_endpoint]
          exact t.property.1
        rw [face₄_true,U.right_endpoint]
        exact t.property.2⟩
      natural := fun _ _ => Subtype.ext rfl }
  left _ := Subtype.ext rfl
  right _ := Subtype.ext rfl

def cellsIso : SimpIso ((U.lastSource a).obj (theta 0).pt) (Pasting.discrete (U.model.four.X a)) :=
  ⟨⟨Subtype.val,fun _ _ => rfl⟩,⟨fun t => ⟨t,trivial⟩,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem last_formula : (U.lastMap a).val (theta 0).pt =
    ((U.cellsIso a).to.thenMap (U.sectionMap a)).thenMap (U.lastIso a).to :=
  Pasting.Map.ext fun {n} t => Subtype.ext
    ((U.labelling.val disk₄).natural (Pasting.Arrow.drop n) (U.column a t.val)).symm

theorem last_weak : (U.lastMap a).Weak := by
  intro x
  have e : x = (theta 0).pt := Subsingleton.elim (α := Unit) _ _
  rw [e,U.last_formula]
  exact ((HEquiv.of_trivial (U.cellsIso a).trivial).comp (U.equivalent a)).comp
    (HEquiv.of_trivial (U.lastIso a).trivial)
end
end Representative
end WeakUnits.Rewriting.Construction
