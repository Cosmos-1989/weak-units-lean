module
public import Geometry.BoundaryEquivalenceSpaces
public import Geometry.LabelNaturality

@[expose] public section

/-! # Exact recovery of strict arrows and the Dwyer–Kan criterion on their labellings -/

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


open Recognition.Rectangular (CoherentLabel Covered single)
open RecognitionTest (admissible ofMap)
variable {A B : Globular.Model 4}

variable (f : Globular.Arrow A B)

abbrev original := originalVertex (C := Globular.source 4) f

theorem ordinary_simplex (k : ℕ) :
    (toRealized A B).app ((MG.localizedPoints (identities (Globular.source 4)) A B).app
      (p := ()) (k := k) f) = Parameters.const (Pasting.simplex k) f.send :=
  (topTheta 4).pull_point (Sites.realize 4) f k

theorem original_realized : representative (original f) = f.send := by
  have h : (representative (original f)).plain =
      (toRealized A B).app (p := ()) (k := 0) (original f) :=
    Representative.vertex (topTheta 4) (Sites.realize 4) (original f)
  have l : (representative (original f)).plain = f.send.plain :=
    h.trans (ordinary_simplex f 0)
  exact congrArg Transform.forget l

theorem original_label : label (original f) = ofMap (T := A.val) f.send := by
  rw [← compatible,original_realized]

theorem source_criterion :
    original f ∈ (equivalences (C := Globular.source 4) A B).obj (op ⦋0⦌) ↔ f.read.DK := by
  refine (mem_equivalences_iff (C := Globular.source 4) A B (original f)).trans ?_
  rw [iso_pointwise,original_realized]
  exact f.criterion

theorem boundary_dk :
    Covered (single (ofMap (T := A.val) f.send)) ↔ f.read.DK := by
  rw [← original_label,← boundary_criterion,iso_pointwise,original_realized]
  exact f.criterion

theorem localized_dk :
    IsIso ((intoHo (Globular.source 4)).map (X := ⟨A⟩) (Y := ⟨B⟩) f) ↔ f.read.DK := by
  have h := (mem_equivalences_iff (C := Globular.source 4) A B (original f)).symm.trans (source_criterion f)
  exact (original_generator (C := Globular.source 4) f) ▸ h

end StrictLabels
end
end WeakUnits.Geometry.Localization
