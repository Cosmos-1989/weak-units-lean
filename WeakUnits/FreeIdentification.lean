module
public import WeakUnits.FreeAssignments

@[expose] public section

/-! # Unique strict identifications over the given skeleton and generators -/
namespace WeakUnits.Theta.Indexed.Computads
open Cells Cells.Plane Cells.Native Cells.Native.Levels
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q R A B C : Four.{0}}
    {I J K O : Type} {b : I → L.wall P}

structure Identification (A B : Four.{0}) where
  hom : StrictMap A B
  inv : StrictMap B A
  forward : hom.seq inv = StrictMap.ident A
  backward : inv.seq hom = StrictMap.ident B

namespace Assignment
variable {u : Assignment L b A} {v : Assignment L b B}
    (a : u.Free) (d : v.Free)

def Free.lift (a : u.Free) (v : Assignment L b B) : StrictMap A B :=
  Classical.choose (a v)

theorem Free.on_data (a : u.Free) (v : Assignment L b B) : u.push (a.lift v) = v :=
  (Classical.choose_spec (a v)).1

theorem twice (a : u.Free) (d : v.Free) :
    (a.lift v).seq (d.lift u) = StrictMap.ident A := by
  apply u.unique a
  rw [push_seq, a.on_data, d.on_data, push_id]

def identify (a : u.Free) (d : v.Free) : Identification A B where
  hom := a.lift v
  inv := d.lift u
  forward := twice a d
  backward := twice d a

theorem agrees (a : u.Free) (d : v.Free) :
    u.inc.seq (identify a d).hom = v.inc ∧
    ∀ i, move (L.map (identify a d).hom) (u.val i) = v.val i :=
  ⟨congrArg inc (a.on_data v), fun i => congrArg (fun s => s.val i) (a.on_data v)⟩

end Assignment

end
end WeakUnits.Theta.Indexed.Computads
