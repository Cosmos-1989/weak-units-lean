module
public import WeakUnits.OccurrenceCuts

@[expose] public section

/-! # Canonical occurrence coordinates for all lower substitutions and simultaneous cuts -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {X Y : Assembly Z} {f : X.Event → Y.Event}

/-- Read the tag at a leaf of any presentation in the coordinates used by
the ordered partitions of its value. -/
def indexAt (X : Assembly Z) (a : Cell3 Z) (e : X.arrow = a) : X.Event → Event a :=
  ((change_iff X (display a)).mp e).choose

theorem changes (X : Assembly Z) (a : Cell3 Z) (e : X.arrow = a) :
    Change X (display a) (indexAt X a e) :=
  ((change_iff X (display a)).mp e).choose_spec.1

def index (X : Assembly Z) : X.Event → Event X.arrow := indexAt X _ rfl

theorem index_change (X : Assembly Z) : Change X (display X.arrow) (index X) :=
  changes _ _ _

theorem natural (m : Change X Y f) (e : Y.arrow = a) :
    indexAt X a (m.sound.1.trans e) = indexAt Y a e ∘ f :=
  (changes _ _ _).coherent (m.thenDo (changes _ _ _))

theorem index_join (X Y : Assembly Z) (e : Fits d X Y)
    (F : (spaceBook Z).Pairing d.lower X.arrow Y.arrow) :
    index (join d X Y e) = F.name ∘ Sum.map (index X) (index Y) :=
  (index_change _).coherent ((Change.under d e (show Fits d (display X.arrow)
    (display Y.arrow) from e) (index_change X) (index_change Y)).thenDo (change_of_pairing e F))

theorem index_order (X : Assembly Z) [DecidableEq X.Event] :
    (∃ g, Change (display X.arrow) X g ∧
      (∀ i, g (index X i) = i) ∧ ∀ j, index X (g j) = j) ∧
    ∀ i j, order X.arrow (index X i) (index X j) ↔ before X.record i j := by
  letI : DecidableEq (display X.arrow).Event := (spaceBook Z).eq _
  exact (index_change X).order

theorem index_cuts (X : Assembly Z) [DecidableEq X.Event] (v : Pair X.arrow)
    {c} (m : Split (top3 Z) X.realizes.events v.left v.right c) :
    v.mark ∘ index X = c :=
  Identifies.cuts X.realizes (represents X.arrow) (index_change X).sound.2 m v.split

theorem index_rename (a : Cell3 Z) : index (display a) = id :=
  (index_change (display a)).no_permutation

end Register
end
end WeakUnits.Rewriting.Marked
