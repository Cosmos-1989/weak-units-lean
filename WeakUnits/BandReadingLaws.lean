module
public import WeakUnits.BandReading

@[expose] public section

variable {width : Nat}

/-! # Strict products after removing all extra symbols -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Tiles WeakUnits.Ordinary
noncomputable section

namespace Reading
variable {T : Frame} (L : T.Laws) {I : T.Units} {e : T.Obj} (E : Frame.Generator I e)
  {d : Nat} {i : Fin width} {b c f : (vertex d width).Ends} {r s t : (Words d width).Ends}


theorem point_heq {p q y z : T.Obj} {x : (T.hom p q).Obj} {v : (T.hom y z).Obj}
    (h : Frame.point x = Frame.point v) : HEq x v := by cases h; rfl

theorem node_heq {p q y z : T.Obj} {x x' : (T.hom p q).Obj} {v v' : (T.hom y z).Obj}
    {a : Iso (T.hom p q) x x'} {b : Iso (T.hom y z) v v'}
    (h : Frame.Box.node a = Frame.Box.node b) : HEq a.to b.to := by cases h; rfl

variable (p : (vertex d width).next.P i b c f)
    (u u' : (Words d width).X b) (v v' : (Words d width).X c)
    (x x' : Cells.Hom (Faces d width) u u') (y y' : Cells.Hom (Faces d width) v v')

theorem face_h :
    HEq (face L E _ ((Faces d width).op (low p u u' v v') x y))
      (T.hor.obj (face L E _ x) (face L E _ y)) := by
  apply point_heq
  have h := Model.cell_h (E.free L) (low p u u' v v') x y (direction p)
  rw [face_eq,face_eq,face_eq] at h
  exact h.trans (Frame.h_point _ _)

theorem top_h :
    HEq (top L E _ ((Faces d width).op (low p u u' v v') x y)
        ((Faces d width).op (low p u u' v v') x' y')).to
      (T.hor.map (top L E _ x x').to (top L E _ y y').to) := by
  have h := Model.top_h (E.free L) (low p u u' v v') x x' y y' (direction p)
  rw [top_eq,top_eq,top_eq] at h
  exact node_heq (h.trans (Frame.Box.h_node _ _))

variable (j : d+1 < width) (w : (Words d width).X b)
  (z z' : Cells.Hom (Faces d width) u' w)

theorem face_v :
    HEq (face L E _ ((Faces d width).op (high j u u' w) x z))
      (T.vert.obj (face L E _ x) (face L E _ z)) := by
  have h := Model.cell_v (E.free L) (high j u u' w) x z (Nat.succ_ne_self d)
  rw [face_eq,face_eq,face_eq] at h
  exact point_heq (h.trans (Frame.v_point _))

theorem top_v :
    HEq (top L E _ ((Faces d width).op (high j u u' w) x z)
        ((Faces d width).op (high j u u' w) x' z')).to
      (T.vert.map (top L E _ x x').to (top L E _ z z').to) := by
  have h := Model.top_v (E.free L) (high j u u' w) x x' z z' (Nat.succ_ne_self d)
  rw [top_eq,top_eq,top_eq] at h
  exact node_heq (h.trans (Frame.Box.v_node _ _))

end Reading

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
