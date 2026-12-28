module
public import WeakUnits.FreeOccurrenceOrder

@[expose] public section

/-! # A specified active map is exactly the ordinal map computed from individual occurrence positions -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Interval.Stack Strict3 Cube CutMaps Cutting Join
open Join.Nerves (comparison induced typeOf)
open Pasting (HEquiv KanTest)
open Pasting.Fillers (Acyclic)

namespace VolumeLabels
open Strict3.Presentation
open Marked.Register
variable {X} {x : X.Arrow₃}

variable (p q : Fibre X.nerve₃ x) (e : (readCell p).base.Refines (readCell q).base)

def Records (d : Maps (readCell p) (readCell q) e) : Prop :=
  ∀ i j (h : Visits e.map i j) k (hk : k ≤ ((readCell p).columns i).n)
    (x : Event ((readCell q).base.label.tile j)),
    (position q j x).val < (d i j h).atV k hk ↔
      (position p i ((readPart e i).embed j h x)).val < k

theorem records_iff (d : Maps (readCell p) (readCell q) e) :
    Records p q e d ↔ (spaceAssembly (X.read₃ x).principal.val).Counts
      (attached₃ (volume (C := stageTwo X.newPos) X.newAdm))
      (b := (readCell p).base) (c := (readCell q).base)
      (readCell p).columns (readCell q).columns e d :=
  counts_iff (read (readCell p).base) (read (readCell q).base) e (readPart e)
    (readCell p).columns (readCell q).columns d

theorem unique {d t : Maps (readCell p) (readCell q) e}
    (h : Records p q e d) (k : Records p q e t) : t = d :=
  (restricts (read (readCell p).base) (read (readCell q).base) e (readPart e)
    (readCell p).columns (readCell q).columns d h).2 _ k

theorem active_on_occurrences (f : (theta 3).hom p.shape q.shape) :
    (Support.thetaSystem 3).active f ∧ X.nerve₃.res f q.label = p.label ↔
      ∃ e : (readCell p).base.Refines (readCell q).base, ∃ d : Maps (readCell p) (readCell q) e,
        Roof.rise d = f ∧ Records p q e d := by
  refine (action p q f).trans ?_
  exact ⟨fun ⟨g,d,w,z⟩ => ⟨g,d,w,(records_iff p q g d).mpr z⟩,
    fun ⟨g,d,w,z⟩ => ⟨g,d,w,(records_iff p q g d).mp z⟩⟩

end VolumeLabels

end FreeTower

end
end WeakUnits.Rewriting
