module
public import Geometry.OccurrenceSlots
public import Geometry.UniversalSubdivisions

@[expose] public section

/-! # The fibre of the comparison functor on a free tower, in local occurrence coordinates -/

namespace WeakUnits.Geometry.Subdivision.Universal.Volumes
open CategoryTheory Labelled Rewriting Rewriting.FreeTower FreeTower.VolumeLabels
open Rewriting.Marked Rewriting.Marked.Register Occurrence
open Theta Collapse WeakUnits.Interval WeakUnits.Interval.Stack Strict3 Cube
noncomputable section

variable {X : FreeTower} {x : X.Arrow₃} (p q : All X x)

abbrev plan := (readCell p.data).base

abbrev tags (i : Place (plan p).shape) := Occ (tile (plan p) i)

def ranks (i : Place (plan p).shape) :
    tags p i →o Fin ((readCell p.data).columns i).n where
  toFun z := position p.data i z.name
  monotone' := by
    rintro u v (rfl|h)
    · exact le_rfl
    exact VolumeLabels.monotone p.data i u.name v.name h

theorem ranks_onto (i : Place (plan p).shape) : Function.Surjective (ranks p i) := by
  intro j
  obtain ⟨u,s⟩ := VolumeLabels.onto p.data i j
  exact ⟨⟨u⟩,s⟩

theorem ranks_empty (i : Place (plan p).shape) :
    ((readCell p.data).columns i).n = 0 ↔ IsEmpty (tags p i) := by
  constructor
  · intro h
    exact ⟨fun z => (ranks p i z).isLt.not_ge (h.le.trans (Nat.zero_le _))⟩
  intro h
  by_contra g
  obtain ⟨z,_⟩ := ranks_onto p i ⟨0,Nat.pos_of_ne_zero g⟩
  exact h.false z

theorem ranks_at_cut (i : Place (plan p).shape) (z : tags p i)
    (k : ℕ) (hk : k ≤ ((readCell p.data).columns i).n) :
    (((readCell p.data).columns i).pair (attached₃ _) k hk).mark z.name = true ↔
      (ranks p i z).val < k :=
  VolumeLabels.at_cut p.data i z.name k hk

theorem presentation_at :
    (lemma_4_1 X x).functor.obj p =
      assembleObj (Spatial.Slots (X.read₃ x)) (Spatial.precedence (X.read₃ x))
        (Spatial.listing (X.read₃ x))
        ((Spatial.fibres (X.read₃ x)).partitioned (attached₃ _)
          ⟨plan p,(readCell p.data).columns⟩) :=
  Spatial.presentation_obj _ ((readIso X x).functor.obj p)

end
end WeakUnits.Geometry.Subdivision.Universal.Volumes
