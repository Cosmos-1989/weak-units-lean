module
public import WeakUnits.ComputadTruncations

@[expose] public section

/-! # Positivity of both boundaries of an arbitrary strict arrow -/

namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Dimension
noncomputable section

theorem face_inert (n j : Nat) (b : Bool) :
    (Support.thetaSystem n).inert (face n j b) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    cases j with
    | zero =>
      cases b
      · exact Strings.vertex_inert (Support.thetaSystem n) 0 _
      · exact Strings.vertex_inert (Support.thetaSystem n) 1 _
    | succ j => exact ⟨Support.Ordinal.inert_id 1,fun _ _ _ => ih j⟩

namespace Internal.Computad
variable (P : Internal.Computad)

/-- The least degree is computed from the cell itself, even if it
is given as a higher identity in the final strict category. -/
theorem principal_dimension (j : Nat) (a : (cells 3 j).obj P.T) (k : Nat) :
    (description 3).HasDimension (P.principalCell j a) k ↔
      degree P.nerve (x := disk 3 j) ((globular 3 j).name a) = k := by
  refine ((description 3).has_dimension_iff _ (topGlobe 3).globe _).trans ?_
  exact iff_of_eq (congrArg (· = k) (TruncationTest.globe_degree
    (B := P.nerve) ((globular 3 j).name a) (disk_globe 3 j)))

theorem genuine_cell {j : Nat} (d : j ≤ 3) (a : (cells 3 j).obj P.T) :
    (description 3).HasDimension (P.principalCell j a) j ↔
      Nondegenerate (Support.thetaSystem 3) P.nerve (x := disk 3 j) ((globular 3 j).name a) := by
  refine (P.principal_dimension j a j).trans ?_
  exact (iff_of_eq (congrArg (degree P.nerve (x := disk 3 j) ((globular 3 j).name a) = ·)
    (disk_size 3 j d).symm)).trans (exact_iff _)

/-- No fullness hypothesis is imposed on either side of the composite.
The hypothesis refers only to the least dimension of the arrow. -/
theorem positive_sides {j : Nat} (a : (cells 3 (j+1)).obj P.T)
    (h : (description 3).HasDimension (P.principalCell (j+1) a) (j+1)) (b : Bool) :
    (description 3).HasDimension (P.principalCell j (side 3 j b P.T a)) j := by
  have t : Nondegenerate (Support.thetaSystem 3) P.nerve (x := disk 3 (j+1))
      ((globular 3 (j+1)).name a) := (P.genuine_cell h.1 a).mp h
  have e : (globular 3 j).name (side 3 j b P.T a) =
      P.nerve.res (face 3 j b) ((globular 3 (j+1)).name a) := by
    apply (globular 3 j).inj
    exact ((globular 3 j).read_name _).trans
      ((congrArg (side 3 j b P.T) ((globular 3 (j+1)).read_name a).symm).trans
        (side_read 3 j b _).symm)
  apply (P.genuine_cell (Nat.le_of_succ_le h.1) _).mpr
  exact e.symm ▸ P.effective _ t _ (inert_nd (face_inert 3 j b))

end Internal.Computad
end
end WeakUnits.StrictTower.Globes
