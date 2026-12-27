module
public import Geometry.RecognitionLocus
public import Geometry.MarkedComparison

@[expose] public section

/-! # Recognition at every point of the derived labelling space -/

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

theorem from_equivalence (r : T.Recursive) (k : CompleteSegal X)
    {j : Transform (T.real .unit) X} (e : Pointwise j) :
    admissible (ofMap (T := T) j) := by
  let q : Family T (fun _ => X) :=
    fun a => (T.label a).seq (Theta.Positive.arrow (site n) (Rectangular.globalMap j a))
  have u : Covers T q := (covers_equiv T.label q (Rectangular.globalMap j)
    (fun _ => rfl) T.complete (fun _ => k) (fun a => by cases a; exact e)).mp (canonical r)
  apply (admissible_iff _).mpr
  have v : Rectangular.restrictLabel q = single (ofMap (T := T) j) := by
    funext a
    cases a
    rfl
  rw [← v]
  exact (Rectangular.strict (fun _ => k) q).mpr u

theorem recognize (k : CompleteSegal X) (t : Top X) (z : space (labellings T X))
    (m : z ∈ locus T X) :
    T.Recursive ∧ ∃ j : Transform (T.real .unit) X, induces z j ∧ Pointwise j ∧
      (∀ x, RealizedEquivalence (j.val x)) ∧
      ∀ l, induces z l → Joined (vertex ((T.real .unit).maps X) j.plain) (vertex _ l.plain) := by
  obtain ⟨u,b,p⟩ := m
  obtain ⟨r,j,e,g,w⟩ := Rectangular.lemma_8_1 T k t u ((admissible_iff _).mp b)
  refine ⟨r,j,((induces_vertex u j).mpr e).trans p,g,fun x => of_hequiv (g x),?_⟩
  intro l h
  exact joined_iff.mpr (w l ((induces_vertex u l).mp (h.trans p.symm)))

theorem exact_locus (k : CompleteSegal X) (t : Top X) (z : space (labellings T X)) :
    z ∈ locus T X ↔ T.Recursive ∧
      ∃ j : Transform (T.real .unit) X, induces z j ∧ Pointwise j := by
  constructor
  · intro m
    obtain ⟨r,j,p,e,_⟩ := recognize k t z m
    exact ⟨r,j,p,e⟩
  rintro ⟨r,j,p,e⟩
  exact ⟨ofMap (T := T) j,from_equivalence r k e,p⟩

theorem detects (k : CompleteSegal X) (t : Top X) {z : space (labellings T X)}
    {j : Transform (T.real .unit) X} (p : induces z j) :
    z ∈ locus T X ↔ T.Recursive ∧ Pointwise j := by
  constructor
  · intro m
    obtain ⟨r,l,_,e,_,w⟩ := recognize k t z m
    exact ⟨r,fun x => HEquiv.transport (Realization.at_shape (joined_iff.mp (w j p)) x) (e x)⟩
  exact fun ⟨r,e⟩ => (exact_locus k t z).mpr ⟨r,j,p,e⟩

end RecognitionTest
end
end WeakUnits.Geometry
