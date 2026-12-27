module
public import Geometry.RecognitionEvaluation

@[expose] public section

/-! # The entire space of comparisons and its homotopy equivalence to the labelling locus -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

open Theta.Strings Theta.Collapse.Wreath
open Cells Cells.Native Cells.Native.Recognition
namespace RecognitionTest
variable {B : Type} {n d w : ℕ} {S : Signature B d w}

open Rectangular (CoherentLabel single Compares Covered maps)
open Outer (CompleteSegal)
open Rect.Multi (Top)
open Realization (Pointwise)
variable {T : Globular n} {X : Pre (theta n)}

open MarkedSpace (project direct rectangular)

theorem marked_stable : Saturated.Stable (selected T X) := by
  unfold selected rectangular
  rw [← MarkedSpace.coherent_image,image_eq ((Disks.rectMarks (T.marks .unit)).coherent_closed _)]
  intro x y h
  erw [Set.mem_preimage,Set.mem_preimage,constant h]
  exact Iff.rfl

theorem admits_marking (k : CompleteSegal X) (t : Top X) : locus T X ⊆ selected T X := by
  intro z h
  obtain ⟨_,j,p,_⟩ := recognize k t z h
  apply (marked_stable (T := T) (X := X) p).mp
  rw [← evaluation_vertex]
  exact (evaluation T X (vertex _ j.plain)).property

abbrev inside (T : Globular n) (X : Pre (theta n)) : Set (selected T X) :=
  {z | z.val ∈ locus T X}

def flatten (h : locus T X ⊆ selected T X) : inside T X ≃ₜ locus T X where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨⟨z.val,h z.property⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

variable (r : T.Recursive) (k : CompleteSegal X) (t : Top X)

def corestrict (r : T.Recursive) (k : CompleteSegal X) (t : Top X) :
    C(equivalences T X, inside T X) :=
  Saturated.map (evaluation T X) (fun x h => (preimage r k t x).mp h)

def classify (r : T.Recursive) (k : CompleteSegal X) (t : Top X) :
    C(equivalences T X, locus T X) :=
  (flatten (T := T) (admits_marking k t)).toContinuousMap.comp (corestrict r k t)

theorem classify_val (z) : (classify r k t z).val = (evaluation T X z.val).val := rfl

theorem classify_vertex (j : Transform (T.real .unit) X) (e : Pointwise j) :
    (classify r k t ⟨vertex _ j.plain,j,e,Joined.refl _⟩).val = vertex _ (ofMap (T := T) j) :=
  evaluation_vertex j

theorem classification : MarkedSpace.IsEquivalence (classify r k t) := by
  have e : MarkedSpace.IsEquivalence (evaluation T X) :=
    (MarkedSpace.comparison (T.marks .unit) X k).toRectangles
  have b : Saturated.Stable (inside T X) :=
    fun _ _ h => invariant (h.map continuous_subtypeVal)
  have w : MarkedSpace.IsEquivalence (corestrict r k t) :=
    Saturated.restrict b e _ (fun _ => rfl) (preimage r k t)
  exact MarkedSpace.IsEquivalence.comp
    ⟨(flatten (T := T) (admits_marking k t)).toHomotopyEquiv,rfl⟩ w

end RecognitionTest
end
end WeakUnits.Geometry
