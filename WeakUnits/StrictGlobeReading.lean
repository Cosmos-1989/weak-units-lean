module
public import WeakUnits.PrincipalStrata
public import WeakUnits.RegisteredSchedule
public import WeakUnits.GlobeLabel

@[expose] public section

/-! # Bijections between internal cells and the two labelled globe models -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

abbrev planar (a : (cells 3 2).obj P.H) := P.partitions.read₂ (P.box a)
abbrev spatial (a : (cells 3 3).obj P.T) := P.partitions.read₃ (P.cube a)

def fromPlane (p : P.partitions.model.Globe₂) : (cells 3 2).obj P.H :=
  (globular 3 2).read (P.partitions.present₂.iso.inv.app (x := (topGlobe 2).obj) p)

def toVolume (p : P.partitions.model.Globe₃) : (cells 3 3).obj P.T :=
  (globular 3 3).read (P.partitions.present₃.iso.inv.app (x := (topGlobe 3).obj) p)

theorem planar_back (p : P.partitions.model.Globe₂) : P.planar (P.fromPlane p) = p :=
  (congrArg P.partitions.read₂ (show P.box (P.fromPlane p) =
    P.partitions.present₂.iso.inv.app (x := (topGlobe 2).obj) p from
      (globular 3 2).name_read _)).trans (P.partitions.present₂.iso.right _)

theorem spatial_back (p : P.partitions.model.Globe₃) : P.spatial (P.toVolume p) = p :=
  (congrArg P.partitions.read₃ (show P.cube (P.toVolume p) =
    P.partitions.present₃.iso.inv.app (x := (topGlobe 3).obj) p from
      (globular 3 3).name_read _)).trans (P.partitions.present₃.iso.right _)

theorem back_planar (a : (cells 3 2).obj P.H) : P.fromPlane (P.planar a) = a :=
  (congrArg ((globular 3 2).read (X := P.H))
    (P.partitions.present₂.iso.left (x := (topGlobe 2).obj) (P.box a))).trans
      ((globular 3 2).read_name _)

theorem back_spatial (a : (cells 3 3).obj P.T) : P.toVolume (P.spatial a) = a :=
  (congrArg ((globular 3 3).read (X := P.T))
    (P.partitions.present₃.iso.left (x := (topGlobe 3).obj) (P.cube a))).trans
      ((globular 3 3).read_name _)

theorem same_plane (a b : (cells 3 2).obj P.H) :
    a = b ↔ (P.planar a).src = (P.planar b).src ∧
      (P.planar a).principal.val = (P.planar b).principal.val := by
  refine ⟨by rintro rfl; exact ⟨rfl,rfl⟩,?_⟩
  rintro ⟨s,e⟩
  have k : P.planar a = P.planar b := Based.same (Label.globe_ext e) 0 (Nat.zero_le _) s
  exact (P.back_planar _).symm.trans ((congrArg P.fromPlane k).trans (P.back_planar _))

theorem same_volume (a b : (cells 3 3).obj P.T) :
    a = b ↔ (P.spatial a).src = (P.spatial b).src ∧
      (P.spatial a).principal.val = (P.spatial b).principal.val := by
  refine ⟨by rintro rfl; exact ⟨rfl,rfl⟩,?_⟩
  rintro ⟨s,e⟩
  have k : P.spatial a = P.spatial b := Based.same (Sheet.globe_ext e) 0 (Nat.zero_le _) s
  exact (P.back_spatial _).symm.trans ((congrArg P.toVolume k).trans (P.back_spatial _))

end
end WeakUnits.StrictTower.Globes.Internal.Computad
