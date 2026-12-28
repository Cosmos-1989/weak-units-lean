module
public import WeakUnits.SentBoundaries

@[expose] public section

/-! # The natural bijection on prescribed boundaries in Proposition 15.1 -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

variable {p : Link U X} {r : Link V Y} {q : Transform U V} {f : Hom X Y}
    (s : Arrow p r q f)

include s in
theorem Arrow.natural (b : OnGrid U m) :
    toSets r (gridAction q b) = setAction f (toSets p b) := by
  obtain ⟨w⟩ := s.over_grid b.2
  have i : toSets p b = ⟨_,w.dom⟩ :=
    (show Correspond p b ⟨_,w.dom⟩ from ⟨_,w.first⟩).forward
  have j : toSets r (gridAction q b) = ⟨_,w.cod⟩ :=
    (show Correspond r (gridAction q b) ⟨_,w.cod⟩ from ⟨_,w.last⟩).forward
  have d := w.original.action
  rw [i,j]
  exact (Sigma.ext d.1 d.2.1).symm

include s in
theorem Arrow.reverse (h : OnSets X m) :
    toGrid r (setAction f h) = gridAction q (toGrid p h) := by
  have w := s.natural (toGrid p h)
  rw [inverse_on_sets] at w
  rw [← w,inverse_on_grid]

open Theta.Direct.Grid renaming components → setsOf
open Recursive.Essential (tupleSets DK)

theorem model_action {U V : (models n).Obj} (f : (models n).Hom U V) :
    (∀ b : OnGrid U.val m, toSets (atModel V) (gridAction f b) =
      setAction ((setsOf n).map f) (toSets (atModel U) b)) ∧
    (∀ h : OnSets ((setsOf n).obj U).val m, toGrid (atModel V)
      (setAction ((setsOf n).map f) h) = gridAction f (toGrid (atModel U) h)) :=
  ⟨(modelSquare (U := U) (V := V) f).natural,
    (modelSquare (U := U) (V := V) f).reverse⟩

theorem fibre_criterion {U V : (models n).Obj} (f : (models n).Hom U V)
    {W : Pre (grid m)} (b : Boxes U.val m W) :
    ∃ d : Joint (atModel U) (atModel V) ((setsOf n).map f) b
        (gridImage f b).boxes (gridImage f b).map,
      DK d.map ↔ ∀ i, Pasting.HEquiv ((gridImage f b).map.val i) := by
  obtain ⟨d⟩ := (modelSquare (U := U) (V := V) f).over_grid b
  have a := (Theta.Positive.Rect.Multi.truncated_iff _).mp (Theta.Direct.Grid.member.mp U.property)
  have t := (Theta.Positive.Rect.Multi.truncated_iff _).mp (Theta.Direct.Grid.member.mp V.property)
  have l := on_grid b a.1 a.2
  have r := on_grid (gridImage f b).boxes t.1 t.2
  exact ⟨d,d.arrow.detects l.1 r.1 l.2 r.2⟩

end
end WeakUnits.Tamsamani.Fibres
