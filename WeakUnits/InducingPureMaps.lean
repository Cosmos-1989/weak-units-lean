module
public import WeakUnits.TowerFromPure

@[expose] public section

/-! # Recognition, realization and uniqueness for a specified pure label -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
open FourNerve
variable {X : Pre (theta 4)}

/-- A map on the realized source induces the prescribed pure label
in the mapping space for the entire positive pure nerve. -/
def InducesLabel (u : Presents X Z) (v : AtThree.FullLabels A Z) (p : Transform (real A) X) :=
  (chartSpace A Z).cls (Classified.restricted ((Realization.insert (marks A)).seq
    (arrow (site 4) p)) u) = (chartSpace A Z).cls v

namespace InducesLabel
variable {u : Presents X Z} {p q : Transform (real A) X}

theorem unique (k : Outer.CompleteSegal X) (l : InducesLabel u v p) (r : InducesLabel u v q) :
    ((real A).maps X).cls p.plain = ((real A).maps X).cls q.plain :=
  Native.Recognition.Rectangular.faithful (marks A) k
    ((readPure_equiv u k.fibrant (all A) PUnit.unit).one (Eq.trans l (Eq.symm r)))

def model (u : Presents X Z) {A : Four.{0}} {p : Transform (real A) X}
    (e : Realization.Pointwise p) : Presents (real A) Z :=
  ⟨u.fibrant,(CompleteDiagram.pureMap p).thenMap u.compare,
    fun t => (e t.val).comp (u.equivalence t)⟩

theorem comparison (l : InducesLabel u v p) (e : Realization.Pointwise p)
    (h : Recursive A) : ComponentComparison v :=
  (canonical_comparison h (model u e)).along u.fibrant l

end InducesLabel

variable (u : Presents X Z) (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X)
include k z

/-- In the pure four-dimensional formulation of Lemma 8.1 we recover
the given labelling, including all nonspherical diagrams. -/
theorem recognition_iff : ComponentComparison v ↔
    Recursive A ∧ ∃ p : Transform (real A) X, Realization.Pointwise p ∧ InducesLabel u v p := by
  constructor
  · intro c
    obtain ⟨q,e⟩ := positive_lift (N := all A) (a := PUnit.unit) u k.fibrant v
    have l := c.along u.fibrant e.symm
    obtain ⟨r,p,w,h⟩ := Classified.full_lift q k z
      (Classified.covers_from_pure q u k.fibrant.injective l)
    refine ⟨r,p,w,?_⟩
    unfold InducesLabel
    rw [h]
    exact e
  rintro ⟨r,p,w,h⟩
  exact h.comparison w r

theorem InducesLabel.pointwise {p : Transform (real A) X} (c : ComponentComparison v)
    (e : InducesLabel u v p) : Realization.Pointwise p := by
  obtain ⟨_,q,w,l⟩ := (recognition_iff u k z).mp c
  exact fun x => Pasting.HEquiv.transport (Realization.at_shape (unique k l e) x) (w x)

end
end WeakUnits.Theta.Indexed
