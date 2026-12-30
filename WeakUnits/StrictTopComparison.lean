module
public import WeakUnits.VolumeFaceValues
public import WeakUnits.StrictSequentialComposition

@[expose] public section

/-! # Equivalence of intrinsic and based top composition, in both directions -/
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

theorem encoded_side (a : (cells 3 3).obj P.T) (e : Bool) :
    P.encode.to.app (x := disk 3 2) ((globular 3 2).name (side 3 2 e P.T a)) =
      P.C.nerve₃.res (face 3 2 e) (P.spatial a) := by
  rw [← P.encoded]
  refine Eq.trans ?_ (P.encode.to.natural (face 3 2 e) ((globular 3 3).name a))
  apply congrArg P.encode.to.app
  apply (globular 3 2).inj
  exact ((globular 3 2).read_name _).trans
    ((congrArg (side 3 2 e P.T) ((globular 3 3).read_name a).symm).trans
      (side_read 3 2 e _).symm)

theorem sides (a b : (cells 3 3).obj P.T) (e f : Bool) :
    side 3 2 e P.T a = side 3 2 f P.T b ↔
      (P.spatial a).src = (P.spatial b).src ∧ ends (P.spatial a) e = ends (P.spatial b) f := by
  rw [← sides_eq,← P.encoded_side,← P.encoded_side]
  constructor
  · exact fun h => congrArg P.encode.to.app (congrArg (globular 3 2).name h)
  intro h
  have u := (P.encode.left _).symm.trans ((congrArg P.encode.inv.app h).trans (P.encode.left _))
  exact ((globular 3 2).read_name _).symm.trans
    ((congrArg (globular 3 2).read u).trans ((globular 3 2).read_name _))

theorem top_iff :
    axis₂ 0 P.T a b c ↔
      (P.spatial a).src = (P.spatial b).src ∧ (P.spatial a).src = (P.spatial c).src ∧
      (P.top a).val.dst = (P.top b).val.src ∧ (P.top a).val.seq (P.top b).val = (P.top c).val := by
  constructor
  · intro h
    have k := top_boundary h
    exact ⟨((P.sides a b true false).mp k.1).1,
      ((P.sides a c false false).mp k.2.1.symm).1,P.sequence h⟩
  rintro ⟨l,r,u,v⟩
  obtain ⟨z,h⟩ := top_exists ((P.sides a b true false).mpr ⟨l,u⟩)
  have e : z = c := (P.same_volume z c).mpr
    ⟨((P.sides z a false false).mp (top_boundary h).2.1).1.trans r,
      (P.sequence h).2.symm.trans v⟩
  exact e ▸ h

variable {i j : P.C.graph.Obj}

theorem packed_iff (x y z : P.C.Top i j) :
    axis₂ 0 P.T (P.pack₃ x) (P.pack₃ y) (P.pack₃ z) ↔
      x.val.dst = y.val.src ∧ x.val.seq y.val = z.val := by
  rw [P.top_iff]
  unfold top
  rw [(P.read_pack₃ x).1,(P.read_pack₃ y).1,(P.read_pack₃ z).1,
    (P.read_pack₃ x).2.1,(P.read_pack₃ y).2.1,(P.read_pack₃ z).2.1]
  exact ⟨fun h => h.2.2,fun h => ⟨rfl,rfl,h⟩⟩

theorem pack_positive (x : P.C.Top i j) :
    ¬ Old 3 P.k (P.pack₃ x) ↔ x ≠ P.C.id₃ (P.C.src x) := by
  rw [P.volume_positive,genuine,genuine]
  exact iff_of_eq (congrArg (fun t => 0 < Rewriting.Cell3.count t) (P.read_pack₃ x).1)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
