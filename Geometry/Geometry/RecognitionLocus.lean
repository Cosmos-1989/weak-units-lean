module
public import Geometry.BoundaryCoverage
public import Geometry.TruncatedSpaces
public import WeakUnits.CanonicalCoverage

@[expose] public section

/-! # The clopen subspace of coherent rectangular labellings passing the fibre tests -/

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

abbrev labellings (T : Globular n) (X : Pre (theta n)) :=
  maps (T.nerve .unit) X

def admissible (u : CoherentLabel T X) : Prop :=
  covers T (Rectangular.read (single u))

theorem admissible_iff (u : CoherentLabel T X) :
    admissible u ↔ Covered (single u) :=
  criteria T (Rectangular.read (single u))

def locus (T : Globular n) (X : Pre (theta n)) : Set (space (labellings T X)) :=
  {z | ∃ u : CoherentLabel T X, admissible u ∧ Joined (vertex _ u) z}

theorem locus_clopen : IsClopen (locus T X) := by
  let E : Set (labels (labellings T X)) :=
    {c | ∃ u : CoherentLabel T X, admissible u ∧ (labellings T X).cls u = c}
  have h : locus T X = label _ ⁻¹' E := by
    ext z
    change (∃ u : CoherentLabel T X, admissible u ∧ Joined (vertex _ u) z) ↔
      ∃ u : CoherentLabel T X, admissible u ∧
        (labellings T X).cls u = label (labellings T X) z
    exact exists_congr fun u => and_congr_right fun _ => by
      rw [joined_labels,at_vertex]
      exact Iff.rfl
  rw [h]
  exact (isClopen_discrete _).preimage (label _).continuous

theorem invariant {z y : space (labellings T X)} (h : Joined z y) :
    z ∈ locus T X ↔ y ∈ locus T X :=
  ⟨fun ⟨u,t,p⟩ => ⟨u,t,p.trans h⟩,fun ⟨u,t,p⟩ => ⟨u,t,p.trans h.symm⟩⟩

theorem at_label (k : CompleteSegal X) (u : CoherentLabel T X) :
    vertex (labellings T X) u ∈ locus T X ↔ admissible u := by
  constructor
  · rintro ⟨v,t,h⟩
    apply (admissible_iff u).mpr
    apply (Rectangular.invariant (U := T) (Y := fun _ => X)
      (u := single v) (v := single u) (fun _ => k) ?_).mp ((admissible_iff v).mp t)
    intro a
    cases a
    exact joined_iff.mp h
  exact fun h => ⟨u,h,Joined.refl _⟩

def ofMap (j : Transform (T.real .unit) X) : CoherentLabel T X :=
  (Ran.coherent (Rect.rho n) (T.nerve .unit) (restrict (site n) X)).app
    ((T.label .unit).seq (Theta.Positive.arrow (site n) j)).plain

def induces (z : space (labellings T X)) (j : Transform (T.real .unit) X) :=
  Joined (vertex _ (ofMap (T := T) j)) z

theorem induces_vertex (u : CoherentLabel T X) (j : Transform (T.real .unit) X) :
    induces (vertex (labellings T X) u) j ↔ Compares u j :=
  joined_iff

end RecognitionTest
end
end WeakUnits.Geometry
