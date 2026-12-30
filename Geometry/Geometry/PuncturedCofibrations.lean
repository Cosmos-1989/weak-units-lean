module
public import Geometry.PuncturedHomotopyPushout
public import Geometry.CoreMappingTests
public import WeakUnits.PuncturedSegal
public import WeakUnits.DiagramWeakDetection

@[expose] public section

/-! # Segal trivial cofibrations on the top and bottom of the punctured square -/
namespace WeakUnits.Geometry.Sites.Punctured
open CategoryTheory Limits
open Theta Theta.Site
noncomputable section
variable {C : Theta.Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : CutMaps.Thin}
    (D : Presentation S A I) (H : Collapse C S) (c : Join.Conical I)
open Theta.Positive

theorem upper :
    Mono (transform (D.includeBar H)) ∧ SegalSpace.equivalences S (transform (D.includeBar H)) :=
  ⟨(mono_iff _).mpr (D.include_mono H),
   (SegalSpace.read_test _).mpr fun _ k => Pasting.HEquiv.of_trivial (D.on_bar H k)⟩

include H in
theorem relative :
    Mono (transform D.base) ∧ SegalSpace.equivalences S (transform D.base) :=
  ⟨(mono_iff _).mpr (D.attachment H).mono,
   (SegalSpace.read_test _).mpr fun _ k => Pasting.HEquiv.of_trivial (D.on_relative H k)⟩

include D H c in
theorem lower :
    Mono (transform A.embed.const) ∧ SegalSpace.equivalences S (transform A.embed.const) := by
  refine ⟨(mono_iff _).mpr (fun _ _ _ _ e => Subtype.ext e),(SegalSpace.read_test _).mpr ?_⟩
  intro T k
  have p := (ObjectKan.characterization D.project).mpr
    (fun i => (Pasting.weakMap_iff _).mpr (D.weak H c i)) T k.injective
  exact p.comp (Pasting.HEquiv.of_trivial (D.on_relative H k))

end
end WeakUnits.Geometry.Sites.Punctured
