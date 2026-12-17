module
public import WeakUnits.RowRegions

@[expose] public section

/-! # The diagram of two-positions over the bases of a three-arrow -/
namespace WeakUnits.Interval.Stack.Over
open Theta Pasting Cutting Words
variable {G C : Type} {M : Model G C} {K : Book M}
    {A B D : Category C} {T : Stack B D} {a : C}
    (U : Lower K B) (V : Lower K D)

include U V
theorem global_tiles (p : Over T a) :
    Nonempty (K.Regions a p.label.tile (fun _ => True) p.label.combine) := by
  have h := p.label.combine_regions U V
  rw [p.total] at h
  exact h

theorem local_tiles {p q : Over T a} (e : p.Refines q) (i : Place p.shape) :
    Nonempty (K.Regions (p.label.tile i) q.label.tile (Visits e.map i)
      (q.label.portion e.map i)) := by
  have h := q.label.part_regions U V e.map i
  rw [e.value] at h
  exact h

theorem nested_tiles (S : Stack A B) (H : Attached K A) (o : ∀ i j : D.Obj, i = j)
    {p q : Over T a} (e : p.Refines q) (i j) (h : Visits e.map i j) (x) :
    (Classical.choice (global_tiles U V q)).name j trivial x =
      (Classical.choice (global_tiles U V p)).name i trivial
        ((Classical.choice (local_tiles U V e i)).name j h x) := by
  apply Book.Regions.nested (W := fun k => Classical.choice (local_tiles U V e k))
  intro t
  have k := Label.combined S H o (p := q.label) e.active t
  rw [e.value] at k
  exact k

noncomputable def assembly (U : Lower K B) (V : Lower K D)
    (S : Stack A B) (T : Stack B D) (H : Attached K A) (G : Grid B D)
    (o : ∀ i j : D.Obj, i = j) (a : C) : Assembly K a (allocation G T a) where
  cell p := (label p).tile
  combine p := (label p).combine
  whole p := Classical.choice (global_tiles U V p)
  part := fun {_ q} e i => (label q).portion (Refines.map e) i
  piece e i := Classical.choice (local_tiles U V e i)
  coherent e i j h x := nested_tiles U V S H o e i j h x

end WeakUnits.Interval.Stack.Over

namespace WeakUnits.Rewriting
open Interval Interval.Stack
variable {P : Rules} {Z : Three P}

theorem spaceLower (Z : Three P) : Lower (spaceBook Z) (strict Z).high.vertical :=
  ⟨fun _ => rfl,fun _ _ e => pair_space (d := .vertical) e⟩

theorem spaceSide (Z : Three P) : Lower (spaceBook Z) (strict Z).high.row :=
  ⟨fun _ => rfl,fun _ _ _ => pair_space (d := .horizontal) trivial⟩

noncomputable def spaceAssembly (a : Cell3 Z) :=
  Over.assembly (spaceLower Z) (spaceSide Z) ((strict Z).grouped .vertical)
    (strict Z).high.stack (attached₃ Z) (spaceGrid Z) (fun _ _ => rfl) a

end WeakUnits.Rewriting
