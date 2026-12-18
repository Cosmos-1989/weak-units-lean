module
public import WeakUnits.RepresentativeCriterion
public import WeakUnits.SpecifiedHoms

@[expose] public section

/-! # Strict maps of representatives compatible with the four globe labels -/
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

open Outer.DK (onHomAt)
open Outer.Transport (underMap)
variable {Y : Pre (theta 4)} (V : Representative Y)
    (F : Transform X Y) (g : StrictMap U.model V.model)

/-- In the last degree only agreement over the prescribed pair of changes
on components is required. The lower labels agree strictly. -/
structure Above : Prop where
  points : ∀ x, (F.val disk₀).app (U.cmp₁.point (a := PUnit.unit) x) = V.cmp₁.point (a := PUnit.unit) (g.obj x)
  edges : ∀ a x, (F.val disk₁).app (U.cmp₁.label x) = V.cmp₁.label (g.one.val a x)
  diagrams : ∀ a x, (F.val disk₂).app (U.cmp₂.label x) = V.cmp₂.label (g.two.val a x)
  changes : ∀ a x, (F.val disk₃).app (U.cmp₃.label x) = V.cmp₃.label (g.three.val a x)
  cells : ∀ a x, Outer.Same (X := T₃ Y) (W := site 0) (E₃ Y) ((F.val disk₄).app (U.cmp₄.label x))
    (V.cmp₄.label (g.four.val a x))

namespace Above
variable {U V F g} (m : U.Above V F g)

def first : Model.Level.Arrow U.level₁ V.level₁ g.one :=
  fun a => onHomAt F (m.points a.src) (m.points a.tgt)

def second : Model.Level.Arrow U.level₂ V.level₂ g.two :=
  fun a => onHomAt (underMap F) (m.edges _ a.src) (m.edges _ a.tgt)

def third : Model.Level.Arrow U.level₃ V.level₃ g.three :=
  fun a => onHomAt (underMap (underMap F)) (m.diagrams _ a.src) (m.diagrams _ a.tgt)

def fourth : Model.Level.Arrow U.level₄ V.level₄ g.four :=
  fun a => onHomAt (underMap (underMap (underMap F))) (m.changes _ a.src) (m.changes _ a.tgt)

theorem holds₁ : Model.Level.Preserves m.first := by
  intro a x
  exact Subtype.ext ((congrArg (F.val disk₁).app (U.one_label x)).trans
    ((m.edges a x).trans (V.one_label _).symm))

theorem holds₂ : Model.Level.Preserves m.second := by
  intro a x
  exact Subtype.ext ((congrArg (F.val disk₂).app (U.two_label x)).trans
    ((m.diagrams a x).trans (V.two_label _).symm))

theorem holds₃ : Model.Level.Preserves m.third := by
  intro a x
  exact Subtype.ext ((congrArg (F.val disk₃).app (U.three_label x)).trans
    ((m.changes a x).trans (V.three_label _).symm))
end Above
end
end Representative
end WeakUnits.Rewriting.Construction
