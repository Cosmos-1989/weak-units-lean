module
public import Geometry.RecognizedPoints
public import Geometry.RestrictEquivalence

@[expose] public section

/-! # The equivalence locus is the preimage of the boundary tests -/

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

abbrev allMaps (T : Globular n) (X : Pre (theta n)) := (T.real .unit).maps X
abbrev selected (T : Globular n) (X : Pre (theta n)) : Set (space (labellings T X)) :=
  rectangular (T.marks .unit) X

def evaluation (T : Globular n) (X : Pre (theta n)) :
    C(space (allMaps T X), selected T X) :=
  (direct (T.marks .unit) X).comp (project (T.marks .unit) X)

theorem evaluation_vertex (j : Transform (T.real .unit) X) :
    (evaluation T X (vertex _ j.plain)).val = vertex _ (ofMap (T := T) j) := by
  let A := T.marks .unit
  let f := Realization.project A X
  let g := Ran.coherent (Rect.rho n) (T.nerve .unit) (restrict (site n) X)
  erw [evaluation,ContinuousMap.comp_apply,MarkedSpace.direct_value]
  change realize g (realize (A.valid X).incl (realize f (vertex _ j.plain))) = _
  unfold vertex
  erw [atSimplex_map,atSimplex_map,atSimplex_map]
  rfl

def equivalences (T : Globular n) (X : Pre (theta n)) : Set (space (allMaps T X)) :=
  {z | ∃ j : Transform (T.real .unit) X, Pointwise j ∧ Joined (vertex _ j.plain) z}

theorem point_in_map (z : space (allMaps T X)) :
    ∃ j : Transform (T.real .unit) X, Joined (vertex _ j.plain) z := by
  obtain ⟨a,p⟩ := Quotient.exists_rep (label (allMaps T X) z)
  refine ⟨Transform.forget a,?_⟩
  rw [Transform.plain_forget,joined_labels,at_vertex]
  exact p

theorem equivalences_iff (z : space (allMaps T X)) {j : Transform (T.real .unit) X}
    (h : Joined (vertex _ j.plain) z) : z ∈ equivalences T X ↔ Pointwise j := by
  constructor
  · rintro ⟨l,w,p⟩ x
    exact HEquiv.transport (Realization.at_shape (joined_iff.mp (p.trans h.symm)) x) (w x)
  exact fun e => ⟨j,e,h⟩

theorem equivalences_clopen : IsClopen (equivalences T X) := by
  let D : Set (labels (allMaps T X)) :=
    {c | ∃ j : Transform (T.real .unit) X, Pointwise j ∧ (allMaps T X).cls j.plain = c}
  have h : equivalences T X = label _ ⁻¹' D := by
    ext z
    unfold equivalences D
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,joined_labels,at_vertex]
    exact Iff.rfl
  rw [h]
  exact (isClopen_discrete _).preimage (label _).continuous

theorem preimage (r : T.Recursive) (k : CompleteSegal X) (t : Top X)
    (z : space (allMaps T X)) :
    z ∈ equivalences T X ↔ (evaluation T X z).val ∈ locus T X := by
  obtain ⟨j,p⟩ := point_in_map z
  have u : induces (evaluation T X z).val j := by
    unfold induces
    rw [← evaluation_vertex]
    exact (p.map (evaluation T X).continuous).map continuous_subtypeVal
  rw [equivalences_iff z p,detects k t u]
  exact ⟨fun e => ⟨r,e⟩,And.right⟩

end RecognitionTest
end
end WeakUnits.Geometry
