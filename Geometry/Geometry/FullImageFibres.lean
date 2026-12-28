module
public import Geometry.FullyFaithfulOnArrows
public import Geometry.EquivalenceOnImages

@[expose] public section

/-! # Full faithfulness on diagrams from equivalence onto the essential image -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open Joyal (full)
open SegalFibre (Detected)
open SimplicialHo (diagrams)
variable {P : X _⦋0⦌ → Prop} {x : Vertices X m} {y : Vertices Y m}
open Joyal.Image (Range Onto Linked Essential incl into FullImage)
variable {f : X ⟶ Y} {g : Y ⟶ Z}

namespace FullyFaithfulDiagrams

theorem comp (h : FullyFaithfulDiagrams f) (k : FullyFaithfulDiagrams g) :
    FullyFaithfulDiagrams (f ≫ g) := by
  refine ⟨FullyFaithful.comp h.functor k.functor, ?_⟩
  intro K
  rw [CategoryTheory.Functor.map_comp]
  exact FullyFaithful.comp (h.diagrams K) (k.diagrams K)

theorem of_equivalence [X.Quasicategory] [Y.Quasicategory] (d : Categorical f) :
    FullyFaithfulDiagrams f :=
  ⟨FullyFaithful.of_equivalence d, fun K => FullyFaithful.of_equivalence (d.onSources K)⟩

theorem inclusion (P : X _⦋0⦌ → Prop) : FullyFaithfulDiagrams (full P).ι :=
  ⟨FullyFaithful.of_iso (fun x => full_maps x),
    fun K => FullyFaithful.of_iso (fun x => diagram_fibre K P x)⟩

theorem of_image [X.Quasicategory] [Y.Quasicategory] (d : Categorical (into f)) :
    FullyFaithfulDiagrams f := by
  let _ := Joyal.full_quasi (Range f)
  exact (of_equivalence d).comp (inclusion (Range f))

end FullyFaithfulDiagrams

/-- The conclusion includes the strict comparison of all diagram arrow
complexes followed by full faithfulness on their homotopy categories. -/
theorem image_diagrams [X.Quasicategory] [Y.Quasicategory] (d : Categorical (into f))
    (K : SSet.{1}) :
    (∀ x y, Detected (onPair ((ihom K).map f) x y)) ∧
    (SSet.mapHomotopyCategory ((ihom K).map f)).Full ∧
    (SSet.mapHomotopyCategory ((ihom K).map f)).Faithful := by
  have h := FullyFaithfulDiagrams.of_image d
  exact ⟨FullyFaithful.pair (f := (ihom K).map f) (h.diagrams K), h.on_ho K⟩

end
end WeakUnits.Geometry.Rectangular
