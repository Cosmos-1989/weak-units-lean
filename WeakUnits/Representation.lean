module
public import WeakUnits.RepresentativeProducts
public import WeakUnits.RimEquivalence

@[expose] public section

/-! # Representation in dimension four by marked unitalization and complete Segal replacement -/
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

open Realization (Pointwise)

def W₄ (T : Pre (theta 4)) := CompleteSegal T ∧ (topRim 3).ZeroFibres T

theorem truncated_realization (c : Outer.Rezk X) : (topRim 3).ZeroFibres U.realization :=
  (topRim 3).reflect (f := U.compare c) U.complete_realization.fibrant.injective
    U.fibrant.injective (U.realization_equivalence c) U.truncated

/-- A recursive comparison of the nonunital four-category with its complete target.
The operations and their laws are fields of the four indexed layers of `U.model`.
The comparisons on hom objects include arbitrary products of the hom labels. -/
structure Recursive : Prop where
  operations : Coherent U.model
  homs : U.RealizedHoms
  composition : U.Products homs
  units : U.RealUnits
  translations : U.Unital
  preserves : U.Paired

theorem recursive (c : Outer.Rezk X) : U.Recursive :=
  ⟨U.coherent c,U.realized_homs c,U.products _,U.real_units c,
    U.unital (U.real_units c) (U.complete_homs c),U.paired (U.real_units c) (U.coherent c)⟩

/-- The equivalence realizes the actual labels, including every prescribed pair
of parallel three-cells. It is a homotopy equivalence in the full diagram category. -/
structure Represents : Prop where
  recursive : U.Recursive
  complete : W₄ U.realization
  realizes : U.Realizes U.labelling
  extendsLabels : U.realizationLabel.seq (arrow (site 4) (U.compare c)) = U.labelling
  universal : U.Universal c
  equivalence : Pointwise (U.compare c)
  inverse : ∃ g : Transform X U.realization,
    (U.realization.maps U.realization).cls ((U.compare c).thenMap g).plain =
      (U.realization.maps U.realization).cls (Transform.id _).plain ∧
    (X.maps X).cls (g.thenMap (U.compare c)).plain = (X.maps X).cls (Transform.id X).plain

theorem represents_target : U.Represents c :=
  ⟨U.recursive c,⟨U.complete_realization,U.truncated_realization c⟩,U.realizes_all,U.square c,
    U.presents c,U.realization_equivalence c,
    (U.realization_equivalence c).local.inverse U.complete_realization (U.targetComplete c)⟩

/-- Representation, using the marked mapping property as the model of
unitalization. No comparison or universal-property assumption on the source. -/
theorem representation (k : W₄ X) : ∃ V : Representative X, V.Represents k.1.complete :=
  ⟨build k.1.fibrant k.2,(build k.1.fibrant k.2).represents_target k.1.complete⟩
end
end Representative
end WeakUnits.Rewriting.Construction
