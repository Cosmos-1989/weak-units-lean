module
public import WeakUnits.ActualDiskReadings

@[expose] public section

/-! # The two sorts of letters and their values in the strict computad -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting (Axis)
variable {a b c : (cells 3 3).obj P.T}

open Rewriting (Cell Cell3 Cube Fill Path)

theorem cube_value (z : P.J) :
    (P.top (P.u z)).val = Cell3.single (Cube.atom P.syntax₃ z) :=
  (congrArg (fun t : P.C.Globe₃ => t.principal.val) (P.actual_cube z)).trans
    (P.C.letter₃_val z)

theorem cube_source {B : Rewriting.Rules} (Z : Rewriting.Three B) (z : Z.shape.Box) :
    (Cell3.single (Cube.atom Z z)).src.src ≠ [] := by
  change ((Cube.atom Z z).atSide false).src ≠ []
  rw [Cube.atom_side]
  change ((Z.side false).insert z).src ≠ []
  rw [Fill.src]
  exact Z.shape.positive z

/-- Reading a nonempty input word fixes the endpoints in the graph. -/
theorem positive_equal (u v : TopCells 3 P.T)
    (e : (P.top u).val = (P.top v).val) (g : (P.top v).val.src.src ≠ []) : u = v := by
  apply (P.same_volume u v).mpr
  have s := (P.top u).property
  rw [e] at s
  exact ⟨(s.endpoints (P.top v).property g).1,e⟩

theorem new_letter (z : P.J) :
    (P.expand (P.C.barPlane.letter₂ (.inl z))).val = P.u z := by
  apply P.positive_equal
  · exact (P.expand_spec _).1.trans ((P.C.decode_new z).trans (P.cube_value z).symm)
  · rw [P.cube_value]
    exact cube_source P.syntax₃ z

theorem map_identity (x : (cells 3 2).obj P.H) :
    (cells 3 3).map P.k (topIdentity 2 P.H x) =
      topIdentity 2 P.T ((cells 3 2).map P.k x) := by
  have e := (P.old_identity _).mp ⟨topIdentity 2 P.H x,rfl⟩
  rw [side_map,side_identity] at e
  exact e

theorem plane_reading (x : (cells 3 2).obj P.H) :
    P.partitions.planeIso.target.to.app (x := disk₃)
      ((globular 3 3).name (topIdentity 2 P.H x)) = P.planar x := by
  let f := (globular 3 3).name (topIdentity 2 P.H x)
  have l : P.partitions.H.res (faces₃.face false) f = P.box x := by
    apply (globular 3 2).inj
    refine (third_side false f).trans ?_
    unfold f box
    erw [Reading.read_name,Reading.read_name,side_identity]
  have e : (Reduction.top 2).r.map ((Reduction.top 3).r.map (faces₃.face false)) =
      (theta 2).unit (topGlobe 2).obj := by
    rw [third_face]
    refine Hom.ext rfl (fun i j _ k => ?_)
    obtain rfl := cross_id k
    exact Hom.ext rfl (fun _ _ _ _ => rfl)
  have m := P.partitions.planeIso.target.to.natural (faces₃.face false) f
  rw [l] at m
  refine Eq.trans ?_ (m.symm.trans (unrestricted₂ P.partitions (P.box x)).symm)
  exact ((congrArg (fun t => P.C.nerve₂.res t
    (P.partitions.planeIso.target.to.app (x := disk₃) f)) e).trans (P.C.nerve₂.ident _)).symm

theorem old_reading (x : (cells 3 2).obj P.H) :
    P.spatial (topIdentity 2 P.T ((cells 3 2).map P.k x)) =
      P.C.third.inc.app (x := disk₃) (P.planar x) := by
  rw [← P.map_identity,← P.plane_reading]
  refine (unrestricted₃ P.partitions _).trans ?_
  unfold cube
  erw [Reading.natural_name]
  exact congrArg (fun t => NatMap.app t (x := disk₃) ((globular 3 3).name (topIdentity 2 P.H x)))
    P.partitions.spaceIso.square

theorem identity_value (x : (cells 3 2).obj P.H) :
    (P.top (topIdentity 2 P.T ((cells 3 2).map P.k x))).val = Cell3.id (P.planar x).principal.val := by
  refine ((Cell3.zero_iff _).mp (P.zero_identity _)).trans (congrArg Cell3.id ?_)
  unfold top
  rw [P.old_reading]
  let p : P.C.Globe₃ := P.C.third.inc.app (x := disk₃) (P.planar x)
  have t : p.project = P.planar x := P.C.third.start.right (x := disk₃) (P.planar x)
  exact ((Rewriting.threeSource P.syntax₃).total p.sheet.down).symm.trans
    (congrArg (fun q : P.C.Globe₂ => q.principal.val) t)

theorem box_value (i : P.I) :
    (P.top (topIdentity 2 P.T ((cells 3 2).map P.k (P.s i)))).val =
      Cell3.id (Cell.box P.syntax₂ i) :=
  (P.identity_value (P.s i)).trans
    (congrArg Cell3.id ((congrArg (fun t : P.C.Globe₂ => t.principal.val)
      (P.actual_box i)).trans (P.C.letter₂_val i)))

theorem box_source (B : Rewriting.Rules) (i : B.Box) : (Cell.box B i).src ≠ [] := by
  change (Path.box B i).src ≠ []
  rw [Path.src_box]
  exact B.positive i

theorem old_letter (i : P.I) :
    (P.expand (P.C.barPlane.letter₂ (.inr i))).val =
      topIdentity 2 P.T ((cells 3 2).map P.k (P.s i)) := by
  apply P.positive_equal
  · exact (P.expand_spec _).1.trans ((P.C.decode_old i).trans (P.box_value i).symm)
  · rw [P.box_value]
    exact box_source P.syntax₂ i

end
end WeakUnits.StrictTower.Globes.Internal.Computad
