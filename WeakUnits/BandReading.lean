module
public import WeakUnits.BandTopProducts
public import WeakUnits.TileFrameGenuine

@[expose] public section

variable {width : Nat}

/-! # Actual faces of the selector in an arbitrary frame -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Tiles WeakUnits.Ordinary
noncomputable section

namespace Reading
variable {T : Frame} (L : T.Laws) {I : T.Units} {e : T.Obj} (E : Frame.Generator I e)
  {d : Nat} {i : Fin width} {b c f : (vertex d width).Ends} {r s t : (Words d width).Ends}

abbrev obj {b : (vertex d width).Ends} (u : (Words d width).X b) : T.Obj :=
  (Model.word (E.free L) u).obj

theorem obj_mul (p : (vertex d width).next.P i b c f) (u : (Words d width).X b) (v : (Words d width).X c) :
    obj L E ((Words d width).op p u v) = T.prod (obj L E u) (obj L E v) :=
  Model.obj_mul _ _ _ _

theorem exists_face (x : (Faces d width).X r) :
    ∃ v : (T.hom (obj L E r.src) (obj L E r.tgt)).Obj,
      Model.cell (E.free L) r x = Frame.point v :=
  E.genuine L (Model.read (E.free L) r x) (Model.start (E.free L) x) (Model.finish (E.free L) x)

def face (r : (Words d width).Ends) (x : (Faces d width).X r) := (exists_face L E x).choose

theorem face_eq (x : (Faces d width).X r) : Model.cell (E.free L) r x = Frame.point (face L E r x) :=
  (exists_face L E x).choose_spec

theorem loop (u : (Words d width).X b) (x : Cells.Hom (Faces d width) u u) :
    I.good (obj L E u) (face L E (bd u u) x) := by
  have k := Model.loop (E.free L) u x
  rw [face_eq] at k
  exact (I.at_point _).mp k

theorem exists_top (x y : (Faces d width).X r) :
    ∃ f : Iso _ (face L E r x) (face L E r y),
      Model.top (E.free L) r x y = Frame.Box.node f := by
  have h := Model.link (E.free L) x y
  rw [face_eq,face_eq] at h
  exact Frame.actual L h

def top (r : (Words d width).Ends) (x y : (Faces d width).X r) := (exists_top L E x y).choose

theorem top_eq (x y : (Faces d width).X r) :
    Model.top (E.free L) r x y = Frame.Box.node (top L E r x y) :=
  (exists_top L E x y).choose_spec

theorem top_id (x : (Faces d width).X r) : top L E r x x = .refl (face L E r x) := by
  apply Frame.node_inj
  exact (top_eq L E x x).symm.trans ((Model.top_id _ _).trans (face_eq L E x))

theorem top_seq (x y z : (Faces d width).X r) :
    top L E r x z = (top L E r x y).trans (top L E r y z) := by
  apply Frame.node_inj
  have k := Model.top_seq (E.free L) x y z
  rw [top_eq,top_eq,top_eq] at k
  exact k.trans (Frame.Box.mul_node _ _)

end Reading

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
