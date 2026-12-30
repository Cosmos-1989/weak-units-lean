module
public import Geometry.BasedRealization

@[expose] public section

/-! # Detection on the realized fundamental group at one vertex -/
namespace WeakUnits.Geometry.Holonomy
open CategoryTheory Opposite
open scoped Simplicial unitInterval
noncomputable section
open Pasting Pasting.Fillers
open Bar.Diagram.Base
variable {X Z : Pasting.Simp} {f : Pasting.Map X Z}

variable (k : KanObject Z) (x : X.obj 0) (h : ∀ t, X.cls x = X.cls t)
    (d : Truncated (closedPaths (f.app x)))

include k h d in
theorem based_iff_components :
    BasedNull f x ↔ Function.Injective (includeLoops f x).components := by
  have e : ∀ i, TrivialFibration (PathObject.ev Z i) :=
    fun i {_ _ _} u => (PathObject.lifts i u).mpr ((cylinder_iff Z).mpr k i u)
  constructor
  · intro b
    have v := null_loops k (x := x) (f := f) (fun u => Loops.null b.forget u)
    exact injective_of_null f x k
      ((null_iff_loops f x h k ((closedIso _).truncated d)).mpr v)
  intro a
  obtain ⟨H,r⟩ := (based_criterion f x h e d).mpr a
  exact realize_based x H r

include k h d in
theorem zero_iff_based : ZeroAt f x ↔ BasedNull f x := by
  refine ⟨fun a => (based_iff_components k x h d).mpr ?_,fun b u => Loops.null b.forget u⟩
  exact injective_of_null f x k
    ((null_iff_loops f x h k ((closedIso _).truncated d)).mpr (null_loops k a))

include k h d in
theorem null_iff_based : (realize f).hom.Nullhomotopic ↔ BasedNull f x :=
  ⟨fun a => (zero_iff_based k x h d).mp (fun u => Loops.null a u),BasedNull.forget⟩

include k h d in
theorem components_iff_zero :
    Function.Injective (includeLoops f x).components ↔ ZeroAt f x :=
  (based_iff_components k x h d).symm.trans (zero_iff_based k x h d).symm

end
end WeakUnits.Geometry.Holonomy
