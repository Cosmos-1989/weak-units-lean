module
public import WeakUnits.RankedColumns
public import WeakUnits.PlanarFibre
public import WeakUnits.SpatialFibre

@[expose] public section

/-! # Ordered partitions of the two positive free computad fibres -/

namespace WeakUnits.Rewriting.Computad
open Theta Collapse Interval Enriched Boundary Stack Strict3 CutMaps Cutting
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z}

namespace PlanarFibre
variable {r : C.Globe₂} (p q : PlanarFibre r)

def partitions (r : C.Globe₂) :
    OrderIso (Fibre.all C.nerve₂ r) (planeAssembly r.principal.val).Partitions :=
  (iso r).trans (planeAssembly r.principal.val).identify.symm

theorem partitions_at :
    (partitions r).to p = (planeAssembly r.principal.val).partitioned (attached₂ P)
      ⟨(erase p).base,(erase p).columns⟩ :=
  (planeAssembly r.principal.val).unpack_partitioned (attached₂ P) _

theorem active_iff_counts (f : Hom p.shape q.shape) :
    (Support.thetaSystem 2).active f ∧ C.nerve₂.res f q.label = p.label ↔
      ∃ e : Column.Refines (erase p).base (erase q).base, ∃ d : Over.Maps (erase p) (erase q) e,
        Over.lift d = f ∧ (planeAssembly r.principal.val).Counts (attached₂ P)
          (b := (erase p).base) (c := (erase q).base) (erase p).columns (erase q).columns e d := by
  constructor
  · rintro ⟨u,k⟩
    have l : (erase q).label.pull f = (erase p).label := congrArg Based.data k
    let e := Over.lower (p := erase p) (q := erase q) u l
    obtain ⟨d,w⟩ := Over.recovers (planeWidth P) (p := erase p) (q := erase q) u l e
    have y := (Over.active_iff (f := d)).mp (w.symm ▸ u)
    exact ⟨e,d,w,((planeAssembly r.principal.val).counts_tracks _ _ _ _).mpr
      ((Over.matches_iff (planeWidth P) (attached₂ P) (planeLower P) y).mp (w.symm ▸ l))⟩
  rintro ⟨e,d,rfl,h⟩
  have g := ((planeAssembly r.principal.val).counts_tracks _ _ _ _).mp h
  have v : Over.Active d := g.active
  have u := Over.active_iff.mpr v
  exact ⟨u,(Based.active_eq (p := view p) (q := view q) (f := Over.lift d) u.1
    ((info q).1.trans (info p).1.symm)).mpr
      ((Over.matches_iff (planeWidth P) (attached₂ P) (planeLower P) v).mpr g)⟩

end PlanarFibre

namespace SpatialFibre
open Strict3.Presentation
variable {r : C.Globe₃} (p q : SpatialFibre r)

def partitions (r : C.Globe₃) :
    OrderIso (Fibre.all C.nerve₃ r) (spaceAssembly r.principal.val).Partitions :=
  (iso r).trans (spaceAssembly r.principal.val).identify.symm

theorem partitions_at :
    (partitions r).to p = (spaceAssembly r.principal.val).partitioned (attached₃ Z)
      ⟨(erase p).base,(erase p).columns⟩ :=
  (spaceAssembly r.principal.val).unpack_partitioned (attached₃ Z) _

theorem active_iff_counts (f : Hom p.shape q.shape) :
    (Support.thetaSystem 3).active f ∧ C.nerve₃.res f q.label = p.label ↔
      ∃ e : (erase p).base.Refines (erase q).base, ∃ d : Maps (erase p) (erase q) e,
        Roof.rise d = f ∧ (spaceAssembly r.principal.val).Counts (attached₃ Z)
          (b := (erase p).base) (c := (erase q).base) (erase p).columns (erase q).columns e d := by
  constructor
  · rintro ⟨u,k⟩
    have l : (erase q).label.pull f = (erase p).label := congrArg Based.data k
    let e := lower (p := erase p) (q := erase q) u l
    obtain ⟨d,w⟩ := recovers (spaceGrid Z) (p := erase p) (q := erase q) u l e
    have y := Roof.active_routes (u := d) (w.symm ▸ u)
    exact ⟨e,d,w,((spaceAssembly r.principal.val).counts_tracks _ _ _ _).mpr
      ((Spatial.matches_iff (d := d) y).mp (w.symm ▸ l))⟩
  rintro ⟨e,d,rfl,h⟩
  have g := ((spaceAssembly r.principal.val).counts_tracks _ _ _ _).mp h
  have v : Roof.Active d := g.active
  have u := Roof.active_rise e.active v
  exact ⟨u,(Based.active_eq (p := view p) (q := view q) (f := Roof.rise d) u.1
    ((info q).1.trans (info p).1.symm)).mpr ((Spatial.matches_iff (d := d) v).mpr g)⟩

end SpatialFibre

end
end WeakUnits.Rewriting.Computad
