module
public import Geometry.ClassifyingBoundaryTests

@[expose] public section

/-! # A label determines precisely one isomorphism class of arrows -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post


open Cells Cells.Native
open Sites (Mapping component)
open Sites.Presented (topTheta)
open Multi.Global (completedInput truncatedGrid)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global
open SSet (π₀ mapπ₀)
open Large (raiseComponents)

namespace StrictLabels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Enriched (asSpace)
open Enriched.Labels (valid positive pureSite rectangles)
open SegalFibre (Detected detect)
variable (A B : Globular.Model 4)

open Enriched.Labels (boundary allTests condition unmarked forgetRect)
open Select (part)
open Recognition.Rectangular (Covered CoherentLabel single)

abbrev coherent := Recognition.Rectangular.maps (A.val.nerve .unit) (target B)

def unmarkedComponents : (coherent A B).components ≃ π₀ (rawRect A B) :=
  (Large.componentEquiv (unmarked A.val (target B))).trans
    (Large.raiseComponents (Large.nerve (unmarked A.val (target B))))

theorem class_exact {u v : CoherentLabel A.val (target B)}
    (h : Covered (single u)) (k : Covered (single v)) :
    inducedIso A B u h = inducedIso A B v k ↔
      (coherent A B).cls u = (coherent A B).cls v :=
  (same_iso A B h k).trans
    ⟨(unmarkedComponents A B).injective (a₁ := (coherent A B).cls u) (a₂ := (coherent A B).cls v),
      fun e => congrArg (unmarkedComponents A B) e⟩

theorem recovered (z : (HomSpace (C := Globular.source 4) A B) _⦋0⦌)
    (e : Covered (single (label z))) :
    (inducedIso A B (label z) e).hom =
      quasiHom (C := Globular.source 4) A B (π₀.mk z) := by
  have h := (mem_equivalences_iff (C := Globular.source 4) A B z).mpr
    ((boundary_criterion z).mpr e)
  let p := π₀.mk (X := EquivSpace (C := Globular.source 4) A B) ⟨z,h⟩
  have r : inducedIso A B (label z) e = isoClasses (C := Globular.source 4) A B p :=
    (classify A B).symm_apply_eq.mpr (classify_arrow A B p).symm
  exact congrArg Iso.hom r

theorem recovery_strict (f : Globular.Arrow A B) (d : f.read.DK) :
    (inducedIso A B (RecognitionTest.ofMap (T := A.val) f.send) ((boundary_dk f).mpr d)).hom =
      (intoHo (Globular.source 4)).map (X := ⟨A⟩) (Y := ⟨B⟩) f := by
  have p := (original_label f).symm
  have h := (boundary_dk f).mpr d
  have r := (recovered A B (original f) (p ▸ h)).trans (original_generator (C := Globular.source 4) f)
  exact (congrArg Iso.hom ((class_exact A B h (p ▸ h)).mpr (congrArg (coherent A B).cls p))).trans r

end StrictLabels
end
end WeakUnits.Geometry.Localization
