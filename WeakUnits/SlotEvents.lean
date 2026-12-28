module
public import WeakUnits.CoherentSlotNames
public import WeakUnits.RankedColumns

@[expose] public section

/-! # The ranks of syntactic tags are exactly the cuts of the actual top strings -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

open Assembly
variable {I : Type} {b₀ : I → Cell3 Z} {S T : I → Prop} {X Y : Assembly Z}
  {m l : (I → Cell3 Z) → Cell3 Z}

open Interval Interval.Stack

variable {p q : Plan a} (s : Whole p)

def tagged (i : Place p.shape) (x : Event (p.label.tile i)) :
    Subtype (((spaceAssembly a).whole p).occ i) :=
  ⟨s.embed i trivial x,trivial,x,
    (congrFun (s.unique ((spaceAssembly a).whole p) i trivial) x).symm⟩

theorem tag_frame (i : Place p.shape) (x : Event (p.label.tile i)) :
    (tagged s i x).val = ((spaceAssembly a).frame p i).name x :=
  congrFun (s.unique ((spaceAssembly a).whole p) i trivial) x

theorem occurrence (i : Place p.shape) (x : Event a) :
    ((spaceAssembly a).whole p).occ i x ↔ ∃ z, s.embed i trivial z = x := by
  rw [s.unique ((spaceAssembly a).whole p)]
  exact ((spaceAssembly a).frame p i).range x

theorem slot_order (i : Place p.shape) (x y : Event (p.label.tile i)) :
    order a (s.embed i trivial x) (s.embed i trivial y) ↔ order (p.label.tile i) x y := by
  rw [s.unique ((spaceAssembly a).whole p)]
  exact ((spaceAssembly a).frame p i).order x y

theorem slot_cut (c : (spaceAssembly a).Entries (category₃ Z) p)
    (i : Place p.shape) (x : Event (p.label.tile i)) (k : Nat) (g : k ≤ (c i).n) :
    ((c i).pair (attached₃ Z) k g).mark x = true ↔
      (((spaceAssembly a).blocks (attached₃ Z) c i).block (tagged s i x)).val < k := by
  have l : tagged s i x =
      (⟨((spaceAssembly a).frame p i).name x, trivial,x,rfl⟩ :
        Subtype (((spaceAssembly a).whole p).occ i)) := Subtype.ext (tag_frame s i x)
  rw [l]
  exact (spaceAssembly a).blocks_at (attached₃ Z) c i k g x

end Register
end
end WeakUnits.Rewriting.Marked
