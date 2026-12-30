module
public import WeakUnits.StrictTopComparison
public import WeakUnits.StrictLowerBoundaries
public import WeakUnits.VolumeEdgeValues

@[expose] public section

/-! # Exact composability tests on zero- and one-dimensional boundaries -/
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

theorem encoded_face (j : Nat) (x : (cells 3 (j+1)).obj P.T) (e : Bool) :
    P.encode.to.app (x := disk 3 j) ((globular 3 j).name (side 3 j e P.T x)) =
    P.C.nerve₃.res (face 3 j e)
      (P.encode.to.app (x := disk 3 (j+1)) ((globular 3 (j+1)).name x)) := by
  refine Eq.trans ?_ (P.encode.to.natural (face 3 j e) ((globular 3 (j+1)).name x))
  apply congrArg P.encode.to.app
  apply (globular 3 j).inj
  exact ((globular 3 j).read_name _).trans
    ((congrArg (side 3 j e P.T) ((globular 3 (j+1)).read_name x).symm).trans
      (side_read 3 j e _).symm)

theorem encoded_inj (j : Nat) (x y : (cells 3 j).obj P.T) :
    P.encode.to.app (x := disk 3 j) ((globular 3 j).name x) =
    P.encode.to.app (x := disk 3 j) ((globular 3 j).name y) ↔ x = y := by
  refine ⟨?_,by rintro rfl; rfl⟩
  intro h
  have u := (P.encode.left _).symm.trans ((congrArg P.encode.inv.app h).trans (P.encode.left _))
  exact ((globular 3 j).read_name _).symm.trans
    ((congrArg (globular 3 j).read u).trans ((globular 3 j).read_name _))

theorem path_eq (a b : TopCells 3 P.T) (e f : Bool) :
    pathSide P.T e a = pathSide P.T f b ↔
      (P.spatial a).src = (P.spatial b).src ∧
      exteriorWord (P.spatial a) e = exteriorWord (P.spatial b) f := by
  unfold pathSide
  rw [← P.encoded_inj 1,P.encoded_face 1,P.encoded_face 1,P.encoded_side,P.encoded_side]
  exact edges_eq _ _ _ _

theorem vertices (a b : TopCells 3 P.T) (e f : Bool) :
    vertexSide P.T e a = vertexSide P.T f b ↔
      endpoint (P.spatial a) e = endpoint (P.spatial b) f := by
  unfold vertexSide pathSide
  rw [← P.encoded_inj 0,P.encoded_face 0,P.encoded_face 0,P.encoded_face 1,P.encoded_face 1,
    P.encoded_side,P.encoded_side]
  exact vertices_eq _ _ _ _

theorem row_iff :
    axis₀ 2 P.T a b c ↔ (P.spatial a).dst = (P.spatial b).src ∧
      (P.spatial c).src = (P.spatial a).src ∧
      Axis.horizontal.lower (P.top a).val (P.top b).val = (P.top c).val := by
  constructor
  · intro h
    have k := row_boundary h
    exact ⟨(P.vertices a b true false).mp k.1,(P.vertices c a false false).mp k.2.1,P.row h⟩
  rintro ⟨m,t,v⟩
  obtain ⟨z,h⟩ := row_exists ((P.vertices a b true false).mpr m)
  have l : (P.spatial z).src = (P.spatial a).src :=
    (P.vertices z a false false).mp (row_boundary h).2.1
  have e := (P.same_volume z c).mpr ⟨l.trans t.symm,(P.row h).symm.trans v⟩
  exact e ▸ h

theorem column_iff :
    axis₁ 1 P.T a b c ↔ (P.spatial a).src = (P.spatial b).src ∧
      (P.spatial c).src = (P.spatial a).src ∧
      Axis.vertical.Fits (P.top a).val.src (P.top b).val.src ∧
      Axis.vertical.lower (P.top a).val (P.top b).val = (P.top c).val := by
  constructor
  · intro h
    have k := column_boundary h
    exact ⟨((P.path_eq a b true false).mp k.1).1,((P.path_eq c a false false).mp k.2.1).1,P.column h⟩
  rintro ⟨m,t,u,v⟩
  obtain ⟨z,h⟩ := column_exists ((P.path_eq a b true false).mpr ⟨m,u⟩)
  have e := (P.same_volume z c).mpr
    ⟨((P.path_eq z a false false).mp (column_boundary h).2.1).1.trans t.symm,
      (P.column h).2.symm.trans v⟩
  exact e ▸ h

end
end WeakUnits.StrictTower.Globes.Internal.Computad
