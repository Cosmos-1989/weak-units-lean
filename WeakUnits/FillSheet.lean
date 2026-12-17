module
public import WeakUnits.FlatSheet

@[expose] public section

/-! # Inserting identity three-arrows over a lower-dimensional label -/
namespace WeakUnits.Rewriting.Strict3
open Theta Interval Stack
variable {E : Type} (M : Strict3 E) (X : Roof)

noncomputable def Inside.fill (Y : Stack.Board) (q : Chain M.low.vertical Y.len) : M.Inside Y where
  obj := q.vertex
  col j := Chain.point M.direct (q.edge j) (Shape.len (Y.slot j))
  src j := (M.e.src _).trans (q.edge_src j)
  dst j := (M.e.dst _).trans (q.edge_dst j)

theorem Inside.fill_base (Y : Stack.Board) (q : Chain M.low.vertical Y.len) :
    (Inside.fill M Y q).base = M.e.string q := by
  apply Chain.eq_edge
  · intro j
    exact (Inside.fill M Y q).base_edge j
  rw [Chain.total_src,Label.base_vertex]
  exact q.total_src.symm.trans (M.e.src q.total).symm

namespace Sheet
noncomputable def fill (p : Label M.low.stack X.down) : M.Sheet X where
  obj _ _ := ()
  col i := Inside.fill M (X.slot i) (p.string i)
  src _ := rfl
  dst _ := rfl

theorem fill_flat (L : Length M.direct) (p : Label M.low.stack X.down) :
    (fill M X p).Flat L := fun _ _ => L.unit _

theorem fill_down (p : Label M.low.stack X.down) : (fill M X p).down = M.e.panel p :=
  Enriched.Panel.ext (fun _ _ => rfl)
    (fun i => Inside.fill_base M (X.slot i) (p.string i))

theorem fill_project (p : Label M.low.stack X.down) : (fill M X p).project = p := by
  unfold project
  rw [fill_down]
  exact Enriched.Panel.ext (fun _ _ => rfl) (fun _ => Chain.ext fun _ _ _ _ => M.se _)

end Sheet
end WeakUnits.Rewriting.Strict3
