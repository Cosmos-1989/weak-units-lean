module
public import WeakUnits.GeneratingTests
public import WeakUnits.TowerFunctor
public import WeakUnits.Representation

@[expose] public section

/-! # A single functorial replacement on complete four-dimensional targets -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure
open Theta.SmallObject
open Theta.Positive.Realization.Completion
namespace Replacement

open Representative (W₄)
open Theta.Positive.Realization (Pointwise Local at_shape)

theorem complete (X : Pre (theta 4)) : Theta.Positive.Outer.CompleteSegal (obj X) :=
  Specified.complete _ _

theorem universal (X : Pre (theta 4)) : Local (unit X) :=
  Specified.equivalence _ local_test _

theorem local_iff (g : Transform X Y) : Local g ↔ Pointwise (map g) :=
  Specified.detects _ local_test _

theorem natural (g : Transform X Y) :
    (unit X).thenMap (map g) = g.thenMap (unit Y) :=
  Theta.Positive.Entire.Fill.natural _ g

theorem id (X : Pre (theta 4)) : map (Transform.id X) = Transform.id (obj X) :=
  Theta.Positive.Entire.Fill.map_id _ _

theorem seq (f : Transform X Y) (g : Transform Y Z) :
    map (f.thenMap g) = (map f).thenMap (map g) :=
  Theta.Positive.Entire.Fill.map_seq _ _ _

theorem stable (k : W₄ X) : W₄ (obj X) := by
  obtain ⟨r,a,b⟩ := (universal X).inverse k.1 (complete X)
  have h : Pointwise r := fun x => ⟨(unit X).val x,at_shape b x,at_shape a x⟩
  exact ⟨complete X,(topRim 3).reflect (f := r) (complete X).fibrant.injective
    k.1.fibrant.injective h k.2⟩

def representative (k : W₄ X) : Representative (obj X) :=
  ⟨(choices X).tower,(complete X).fibrant,(stable k).2⟩

theorem compared (k : W₄ X) : Pointwise (unit X) :=
  Specified.pointwise _ local_test k.1

theorem representation (k : W₄ X) :
    Pointwise ((representative k).compare (complete X).complete) :=
  (representative k).realization_equivalence (complete X).complete
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
