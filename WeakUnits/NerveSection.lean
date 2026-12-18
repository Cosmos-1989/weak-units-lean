module
public import WeakUnits.SectionLemma
public import WeakUnits.RecoverLeg

@[expose] public section

/-! # A single zigzag of bisimplicial homotopies in all diagram degrees -/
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

open Representative (W₄ Morphism)
open Theta.Positive Theta.Positive.Realization
open Ordinary (RelFun)
variable {a : W₄ X} {b : W₄ Y} {c : W₄ Z} {f : Transform X Y} {g : Transform Y Z}

open Coreflection Rezk

theorem weak_laws : WeakLaws models where
  compose h k x := Pasting.HEquiv.comp (h x) (k x)
  cancel k hk x := Pasting.HEquiv.cancel_right (k x) (hk x)

/-- The four vertical homotopies commute with both simplicial structures. -/
theorem vertical_section :
    Nonempty (VerticalHomotopy (nerveMap (.identity models)) (nerveMap replacement)) ∧
    Nonempty (VerticalHomotopy (nerveMap replacement) (nerveMap markedReplacement)) ∧
    Nonempty (VerticalHomotopy (nerveMap bridge) (nerveMap markedReplacement)) ∧
    Nonempty (VerticalHomotopy (nerveMap bridge) (nerveMap realization)) :=
  ⟨⟨bisimplicial fourth weak_laws⟩,⟨bisimplicial third weak_laws⟩,
    ⟨bisimplicial second weak_laws⟩,⟨bisimplicial first weak_laws⟩⟩

end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
