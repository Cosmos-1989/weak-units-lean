module
public import WeakUnits.UniversalSolids

@[expose] public section

/-! # Coherent identifications for all three stages of a free nonunital computad -/
namespace WeakUnits.Theta.Indexed.Computads
open Cells Cells.Plane Cells.Native Cells.Native.Levels
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q R A B C : Four.{0}}
    {I J K O : Type} {b : I → L.wall P}

/-- An arbitrary free adjoining step. The walls are parallel pairs
in the supplied lower skeleton. -/
structure Adjoin (L : CellLevel n) (P : Four.{0}) where
  labels : Type
  border : labels → L.wall P
  out : Four.{0}
  attach : Assignment L border out
  universal : attach.Free

namespace Adjoin
open Assignment Canonical
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out) (Z : Adjoin at₃ Y.out)

abbrev E := Fibre X.border

def pathIso : Identification (free₁ X.E) X.out :=
  identify (free_paths X.border) X.universal

abbrev sides₂ := mapped at₂ X.pathIso Y.border
abbrev G := Fibre (sides₂ X Y)

def planeIso : Identification (free₂ (G X Y)) Y.out :=
  identify (free_planes (sides₂ X Y)) (Y.attach.rebase_free X.pathIso Y.universal)

abbrev sides₃ := mapped at₃ (planeIso X Y) Z.border
abbrev H := Fibre (sides₃ X Y Z)

def volumeIso : Identification (free₃ (H X Y Z)) Z.out :=
  identify (free_volumes (sides₃ X Y Z)) (Z.attach.rebase_free (planeIso X Y) Z.universal)

theorem on_edges :
    (edges X.border).inc.seq X.pathIso.hom = X.attach.inc ∧
      ∀ i, move X.pathIso.hom.one ((edges X.border).val i) = X.attach.val i :=
  agrees (free_paths X.border) X.universal

theorem on_faces :
    (faces (sides₂ X Y)).inc.seq (planeIso X Y).hom = X.pathIso.hom.seq Y.attach.inc ∧
      ∀ i, move (planeIso X Y).hom.two ((faces (sides₂ X Y)).val i) = Y.attach.val i :=
  agrees (free_planes (sides₂ X Y)) (Y.attach.rebase_free X.pathIso Y.universal)

theorem on_solids :
    (solids (sides₃ X Y Z)).inc.seq (volumeIso X Y Z).hom = (planeIso X Y).hom.seq Z.attach.inc ∧
      ∀ i, move (volumeIso X Y Z).hom.three ((solids (sides₃ X Y Z)).val i) = Z.attach.val i :=
  agrees (free_volumes (sides₃ X Y Z)) (Z.attach.rebase_free (planeIso X Y) Z.universal)

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
