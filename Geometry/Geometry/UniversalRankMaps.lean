module
public import Geometry.UniversalRanks

@[expose] public section

/-! # Actual maps are determined by the cut counts on each visited slot -/

namespace WeakUnits.Geometry.Subdivision.Universal.Volumes
open CategoryTheory Labelled Rewriting Rewriting.FreeTower FreeTower.VolumeLabels
open Rewriting.Marked Rewriting.Marked.Register Occurrence
open Theta Collapse WeakUnits.Interval WeakUnits.Interval.Stack Strict3 Cube
noncomputable section

variable {X : FreeTower} {x : X.Arrow₃} (p q : All X x)

open Strict3.Presentation
variable (e : (plan p).Refines (plan q))

abbrev Roads := Maps (readCell p.data) (readCell q.data) e

def Restricts (d : Roads p q e) : Prop :=
  ∀ i j (h : Visits e.map i j) k (hk : k ≤ ((readCell p.data).columns i).n)
    (z : tags q j), (ranks q j z).val < (d i j h).atV k hk ↔
      (ranks p i (within e i j h z)).val < k

theorem records (d : Roads p q e) :
    Restricts p q e d ↔ Records p.data q.data e d := by
  constructor
  · intro H i j h k hk z
    have f := H i j h k hk ⟨z⟩
    change _ ↔ (position p.data i (within e i j h ⟨z⟩).name).val < k at f
    rw [within_name e i j h (readPart e i)] at f
    exact f
  intro H i j h k hk z
  change _ ↔ (position p.data i (within e i j h z).name).val < k
  rw [within_name e i j h (readPart e i)]
  exact H i j h k hk z.name

theorem restricts_unique (d t : Roads p q e)
    (h : Restricts p q e d) (l : Restricts p q e t) : d = t :=
  VolumeLabels.unique _ _ _ ((records _ _ _ _).mp l) ((records _ _ _ _).mp h)

theorem map_iff (f : (theta 3).hom p.data.shape q.data.shape) :
    (∃ u : p ⟶ q, u.val = f) ↔
      ∃ e : (plan p).Refines (plan q), ∃ d : Roads p q e,
        Roof.rise d = f ∧ Restricts p q e d := by
  refine Iff.trans ?_ ((active_on_occurrences p.data q.data f).trans ?_)
  · exact ⟨fun ⟨u,h⟩ => h ▸ u.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩
  exact exists_congr fun g => exists_congr fun d =>
    and_congr Iff.rfl (records p q g d).symm

theorem comparison_map (u : (lemma_4_1 X x).functor.obj p ⟶
    (lemma_4_1 X x).functor.obj q) :
    ∃ e : (plan p).Refines (plan q), ∃! d : Roads p q e, Restricts p q e d := by
  let f := (lemma_4_1 X x).functor.preimage u
  obtain ⟨g,d,_,h⟩ := (map_iff p q f.val).mp ⟨f,rfl⟩
  exact ⟨g,d,h,fun _ t => restricts_unique _ _ _ _ _ t h⟩

end
end WeakUnits.Geometry.Subdivision.Universal.Volumes
