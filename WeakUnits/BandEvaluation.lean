module
public import WeakUnits.BandLayer

@[expose] public section

variable {width : Nat}

/-! # Reading two-cells and their unique three-dimensional comparisons -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Tiles
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
noncomputable section

namespace Model
variable {d : Nat} {i j : Fin width} {G : Grid} {D : Domain G}
    (E : Free D) {b c f : (vertex d width).Ends} {r s t : (Words d width).Ends}


abbrev cell (r : (Words d width).Ends) (x : (Faces d width).X r) := (read E r x).cell

theorem face (x : (Faces d width).X r) : Face (cell E r x) := (read E r x).tile.strip.face

theorem start (x : (Faces d width).X r) : G.src (cell E r x) = (word E r.src).obj :=
  (read E r x).tile.strip.start.trans (congrArg Tiles.Action.obj (read_src E x))

theorem finish (x : (Faces d width).X r) : G.tgt (cell E r x) = (word E r.tgt).obj :=
  (read E r x).tile.strip.finish.trans (congrArg Tiles.Action.obj (read_tgt E x))

theorem loop (x : (Words d width).X b) (q : Cells.Hom (Faces d width) x x) :
    D.marked (cell E (bd x x) q) :=
  Band.loop E _ ((read_src E _).trans (read_tgt E _).symm)

theorem next_read (p : (Words d width).next.P i r s t) (x : (Faces d width).X r) (y : (Faces d width).X s)
    (h : i.val ≠ d) : (read E r x).tgt = (read E s y).src := by
  rw [read_tgt,read_src]
  cases p with
  | top _ => rfl
  | low p => exact False.elim (h (direction p))

theorem cell_h (p : (Words d width).next.P i r s t) (x : (Faces d width).X r) (y : (Faces d width).X s)
    (h : i.val = d) :
    cell E t ((Faces d width).op p x y) = cell E r x ⊠ cell E s y := by
  unfold cell
  rw [read_mul,mix,ite_eq_left h]
  rfl

theorem cell_v (p : (Words d width).next.P i r s t) (x : (Faces d width).X r) (y : (Faces d width).X s)
    (h : i.val ≠ d) :
    cell E t ((Faces d width).op p x y) = cell E r x ◇ cell E s y := by
  unfold cell
  rw [read_mul,mix,ite_eq_right h,Band.seq_cell (next_read E p x y h)]

theorem parallel (x y : (Faces d width).X r) : Band.Parallel (read E r x) (read E r y) :=
  ⟨(read_src E x).trans (read_src E y).symm,(read_tgt E x).trans (read_tgt E y).symm⟩

def top (r : (Words d width).Ends) (x y : (Faces d width).X r) := Band.top E _ _ (parallel E x y)

theorem link (x y : (Faces d width).X r) : top E r x y ∶ cell E r x ⟹ cell E r y :=
  Band.link E _

theorem top_id (x : (Faces d width).X r) : top E r x x = cell E r x := Band.top_id E _

theorem top_seq (x y z : (Faces d width).X r) : top E r x z = top E r x y ≫ top E r y z :=
  (Band.top_seq E (parallel E x y) (parallel E y z)).symm

end Model
end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
