module
public import WeakUnits.PathsStage

@[expose] public section

/-! # The universal property of adjoining generators to a nonunital skeleton -/
namespace WeakUnits.Theta.Indexed.Computads
open Cells Cells.Plane Cells.Native Cells.Native.Levels
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q R A B C : Four.{0}}
    {I J K O : Type} {b : I → L.wall P}

/-- An assignment of the new letters over a map on the old skeleton. -/
structure Assignment (L : CellLevel n) {P : Four.{0}} (b : I → L.wall P) (A : Four.{0}) where
  inc : StrictMap P A
  val : I → Total (L.layer A)
  side : ∀ i, (val i).1 = (L.base inc).map (b i)

namespace Assignment
variable (u : Assignment L b A)

theorem ext {u v : Assignment L b A} (f : u.inc = v.inc) (g : ∀ i, u.val i = v.val i) :
    u = v := by
  cases u
  cases v
  cases f
  cases funext g
  rfl

def push (f : StrictMap A B) : Assignment L b B where
  inc := u.inc.seq f
  val i := move (L.map f) (u.val i)
  side i := by
    change (L.base f).map (u.val i).1 = _
    rw [u.side, L.compose]
    rfl

theorem push_id : u.push (StrictMap.ident A) = u :=
  ext rfl fun i => L.id_cell (u.val i)

theorem push_seq (f : StrictMap A B) (g : StrictMap B C) :
    u.push (f.seq g) = (u.push f).push g :=
  ext rfl fun i => L.seq_cell f g (u.val i)

/-- The extension is free if all assignments extend uniquely. Targets
carry the four strict products where defined, with no unit condition. -/
def Free : Prop :=
  ∀ {B : Four.{0}} (v : Assignment L b B),
    ∃ f : StrictMap A B, u.push f = v ∧ ∀ g, u.push g = v → g = f

theorem unique (h : u.Free) {f g : StrictMap A B} (e : u.push f = u.push g) : f = g := by
  obtain ⟨_,_,k⟩ := h (u.push g)
  exact (k f e).trans (k g rfl).symm

end Assignment

end
end WeakUnits.Theta.Indexed.Computads
