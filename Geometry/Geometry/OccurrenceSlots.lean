module
public import Geometry.OccurrenceRegions

@[expose] public section

/-! # The actual disjoint-sum coordinates and strictly transitive slot inclusions -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}
open Rewriting Marked Register WeakUnits.Interval WeakUnits.Interval.Stack
variable {P : Rules} {Z : Three P} {x : Cell3 Z} {p q t : Plan x}

abbrev tile (p : Plan x) (i : Place p.shape) : Cell3 Z := p.label.tile i

def slot (p : Plan x) (i : Place p.shape) : Occ (tile p i) ↪o Occ x :=
  Regions.enter ((spaceAssembly x).whole p) i trivial

def within (e : p.Refines q) (i : Place p.shape) (j : Place q.shape)
    (h : Visits e.map i j) : Occ (tile q j) ↪o Occ (tile p i) :=
  Regions.enter ((spaceAssembly x).piece e i) j h

def allSlots (p : Plan x) :
    Regions.Bundle (spaceBook Z) (tile p) (fun _ => True) ≃o Occ x :=
  Regions.decomposition ((spaceAssembly x).whole p)

def localSlots (e : p.Refines q) (i : Place p.shape) :
    Regions.Bundle (spaceBook Z) (tile q) (Visits e.map i) ≃o Occ (tile p i) :=
  Regions.decomposition ((spaceAssembly x).piece e i)

theorem slot_name (s : Whole p) (i : Place p.shape) (u : Occ (tile p i)) :
    (slot p i u).name = s.embed i trivial u.name :=
  (congrFun (s.unique ((spaceAssembly x).whole p) i trivial) u.name).symm

theorem within_name (e : p.Refines q) (i : Place p.shape) (j : Place q.shape)
    (h : Visits e.map i j) (s : Part e i) (u : Occ (tile q j)) :
    (within e i j h u).name = s.embed j h u.name :=
  (congrFun (s.unique ((spaceAssembly x).piece e i) j h) u.name).symm

theorem slot_within (e : p.Refines q) (i : Place p.shape) (j : Place q.shape)
    (h : Visits e.map i j) :
    (within e i j h).trans (slot p i) = slot q j := by
  ext y
  apply (names _ _).injective
  exact ((spaceAssembly x).coherent e i j h y.name).symm

theorem within_trans (e : p.Refines q) (f : q.Refines t) (g : p.Refines t)
    (i : Place p.shape) (j : Place q.shape) (k : Place t.shape)
    (h : Visits e.map i j) (l : Visits f.map j k) (m : Visits g.map i k) :
    (within f j k l).trans (within e i j h) = within g i k m := by
  ext y
  apply (slot p i).injective
  change ((within e i j h).trans (slot p i)) (within f j k l y) =
    ((within g i k m).trans (slot p i)) y
  rw [slot_within,slot_within]
  exact DFunLike.congr_fun (slot_within f j k l) y

end
end WeakUnits.Geometry.Occurrence
