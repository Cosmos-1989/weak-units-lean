module
public import WeakUnits.ColumnCollapse

@[expose] public section

/-! # The right adjoint agrees with slotwise composition of top strings -/

namespace WeakUnits
open Theta Collapse Interval Stack Rewriting Strict3 Cube CutMaps Cutting Join
noncomputable section

namespace Rewriting.Computad
variable {P : Rules} {Z : Three P} {C : Computad Z}

namespace PlanarFibre
variable {r : C.Globe₂} (p q : PlanarFibre r)

def foldTop : PlanarFibre r := (projection r).lift.app ((projection r).project.app p)

theorem folded : (planeAssembly r.principal.val).Collapsed
    (erase p).columns (erase q).columns ↔ q = foldTop p := by
  constructor
  · intro u
    have k := u.short
    obtain ⟨e,_⟩ := u
    have b : q.IsBase := k
    have v : (projection r).project.app p = (projection r).project.app q :=
      (projection_at _ _).trans (e.trans (projection_at _ _).symm)
    exact (((projection r).image q).mp b).symm.trans (congrArg (projection r).lift.app v.symm)
  rintro rfl
  have k : (foldTop p).IsBase := (projection r).lands _
  exact (planeAssembly r.principal.val).contracted (planeLength P)
    (erase p).columns (erase (foldTop p)).columns
    ((projection_at _ _).symm.trans (((projection r).retract _).symm.trans (projection_at _ _)))
    (k)

theorem fold_universal (b : q.IsBase) :
    q.Refines p ↔ q.Refines (foldTop p) := by
  have h : (projection r).lift.app ((projection r).project.app q) = q :=
    ((projection r).image _).mp b
  exact ⟨fun u => by
    have v := (projection r).lift.mono ((projection r).project.mono u)
    rw [h] at v
    exact v,fun u => (Fibre.all C.nerve₂ r).trans u ((projection r).counit p)⟩

end PlanarFibre

namespace SpatialFibre
variable {r : C.Globe₃} (p q : SpatialFibre r)

def foldTop : SpatialFibre r := (projection r).lift.app ((projection r).project.app p)

theorem folded : (spaceAssembly r.principal.val).Collapsed
    (erase p).columns (erase q).columns ↔ q = foldTop p := by
  constructor
  · intro u
    have k := u.short
    obtain ⟨e,_⟩ := u
    have b : q.IsBase := fun i j => k ⟨i,j⟩
    have v : (projection r).project.app p = (projection r).project.app q :=
      (projection_at _ _).trans (e.trans (projection_at _ _).symm)
    exact (((projection r).image q).mp b).symm.trans (congrArg (projection r).lift.app v.symm)
  rintro rfl
  have k : (foldTop p).IsBase := (projection r).lands _
  exact (spaceAssembly r.principal.val).contracted (topLength Z)
    (erase p).columns (erase (foldTop p)).columns
    ((projection_at _ _).symm.trans (((projection r).retract _).symm.trans (projection_at _ _)))
    (fun j => k j.1 j.2)

theorem fold_universal (b : q.IsBase) :
    q.Refines p ↔ q.Refines (foldTop p) := by
  have h : (projection r).lift.app ((projection r).project.app q) = q :=
    ((projection r).image _).mp b
  exact ⟨fun u => by
    have v := (projection r).lift.mono ((projection r).project.mono u)
    rw [h] at v
    exact v,fun u => (Fibre.all C.nerve₃ r).trans u ((projection r).counit p)⟩

end SpatialFibre

end Rewriting.Computad

end
end WeakUnits
