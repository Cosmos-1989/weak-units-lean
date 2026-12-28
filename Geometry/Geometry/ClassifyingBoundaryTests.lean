module
public import Geometry.UnmarkedBoundarySpaces
public import Geometry.EquivalenceClasses

@[expose] public section

/-! # Classification of isomorphisms in the homotopy category by boundary-covering labels -/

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

abbrev Isos := quasiImage (C := Globular.source 4) A ≅ quasiImage (C := Globular.source 4) B

def classify : Isos A B ≃ π₀ (tests A B : SSet) :=
  (isoClasses (C := Globular.source 4) A B).symm.trans
    (Equiv.ofBijective _ (detected_tests A B).simplicial)

theorem classify_arrow (p : π₀ (EquivSpace (C := Globular.source 4) A B)) :
    classify A B (isoClasses (C := Globular.source 4) A B p) =
      mapπ₀ (evaluateEquiv A B) p :=
  congrArg (mapπ₀ (evaluateEquiv A B))
    ((isoClasses (C := Globular.source 4) A B).symm_apply_apply p)

def testPoint (u : CoherentLabel A.val (target B)) (h : Covered (single u)) :
    (tests A B : SSet) _⦋0⦌ :=
  ⟨⟨u⟩,(Select.vertex (rawTest A B) ⟨u⟩).mpr h⟩

def inducedIso (u : CoherentLabel A.val (target B)) (h : Covered (single u)) : Isos A B :=
  (classify A B).symm (π₀.mk (testPoint A B u h))

theorem onto (e : Isos A B) :
    ∃ (u : CoherentLabel A.val (target B)) (h : Covered (single u)), inducedIso A B u h = e := by
  obtain ⟨z,w⟩ := π₀.mk_surjective (classify A B e)
  have h : Covered (single (T := A.val) (X := target B) z.val.down) :=
    (Select.vertex (rawTest A B) z.val).mp z.property
  exact ⟨z.val.down,h,(congrArg (classify A B).symm w).trans ((classify A B).symm_apply_apply e)⟩

theorem recognizes_iso : Nonempty (Isos A B) ↔
    ∃ u : CoherentLabel A.val (target B), Covered (single u) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨u,h,_⟩ := onto A B e
    exact ⟨u,h⟩
  rintro ⟨u,h⟩
  exact ⟨inducedIso A B u h⟩

theorem same_iso {u v : CoherentLabel A.val (target B)}
    (h : Covered (single u)) (k : Covered (single v)) :
    inducedIso A B u h = inducedIso A B v k ↔
      π₀.mk (X := rawRect A B) (ULift.up u) = π₀.mk (X := rawRect A B) (ULift.up v) := by
  constructor
  · intro e
    exact congrArg (mapπ₀ (tests A B).ι) ((classify A B).symm.injective e)
  exact fun e => congrArg (classify A B).symm (Selected.injective (rawTest A B)
    (a₁ := π₀.mk (testPoint A B u h)) (a₂ := π₀.mk (testPoint A B v k)) e)

end StrictLabels
end
end WeakUnits.Geometry.Localization
