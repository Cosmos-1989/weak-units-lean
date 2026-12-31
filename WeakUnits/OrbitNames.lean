module
public import WeakUnits.MarkedCrossings

@[expose] public section

/-! # The relation read in every transported word is the intrinsic occurrence order -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders Marked Cutting
variable {P : Rules} {Z : Three P} {I : Type}
variable {l k m : Steps3 Z}
theorem tracks_iff {w : List (Fin l.length)} : tracks l w k ↔ Graph l k w := by
  exact ⟨fun ⟨t,p,e,d⟩ => ⟨t,crossing_path.mp p,e,d⟩,
    fun ⟨t,p,e,d⟩ => ⟨t,crossing_path.mpr p,e,d⟩⟩

theorem tracks_eq (l : Steps3 Z) : tracks l = (orbitEvents l).run :=
  funext fun _ => funext fun _ => propext tracks_iff

theorem earlier_iff {i j : Fin l.length} : earlier l i j ↔ precedes l i j := by
  constructor
  · intro e s
    exact e (labels s.val) (plain s.val) (tracks_iff.mpr ⟨s.val,s.property,rfl,rfl⟩)
  intro e w k h
  obtain ⟨t,r,rfl,rfl⟩ := tracks_iff.mp h
  exact e ⟨t,r⟩

/-- View all histories over the same square-exchange class. -/
def onClass (k : Steps3 Z) {a : Steps3 Z → Prop} (e : orbit k = a) :
    Events (orbitModel Z) a (Fin k.length) := e ▸ orbitEvents k

theorem onClass_spec (k : Steps3 Z) {a : Steps3 Z → Prop} (e : orbit k = a) :
    (onClass k e).run = (orbitEvents k).run ∧ (onClass k e).rel = (orbitEvents k).rel := by
  cases e
  exact ⟨rfl,rfl⟩

def basedOn (h : orbit l k) : Events (orbitModel Z) (orbit l) (Fin k.length) :=
  onClass k (orbit_eq.mpr (orbit_iff.mp h)).symm

theorem based_run (h : orbit l k) :
    (basedOn h).run = tracks k := by
  rw [tracks_eq]
  exact (onClass_spec _ _).1

theorem based_order (h : orbit l k) :
    (basedOn h).rel = earlier k := by
  have s : (orbitEvents k).rel = earlier k :=
    funext fun _ => funext fun _ => propext earlier_iff.symm
  rw [← s]
  exact (onClass_spec _ _).2

end WeakUnits.Rewriting.Syntax
