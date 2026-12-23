module
public import WeakUnits.BandEvaluation

@[expose] public section

/-! # Compatibility of the top-cell assignment with free products -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Tiles
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
noncomputable section

namespace Model
variable {d : Nat} {i j : Fin 4} {G : Grid} {D : Domain G}
    (E : Free D) {b c f : (vertex d).Ends} {r s t : (Words d).Ends}


variable (p : (Words d).next.P i r s t) (x x' : (Faces d).X r) (y y' : (Faces d).X s)

theorem top_h (h : i.val = d) :
    top E t ((Faces d).op p x y) ((Faces d).op p x' y') =
      top E r x x' ⊠ top E s y y' := by
  refine Eq.trans ?_ (Band.top_h E (parallel E x x') (parallel E y y')).symm
  apply Band.top_congr
  · rw [read_mul,mix,ite_eq_left h]
  rw [read_mul,mix,ite_eq_left h]

theorem top_v (h : i.val ≠ d) :
    top E t ((Faces d).op p x y) ((Faces d).op p x' y') =
      top E r x x' ◇ top E s y y' := by
  refine Eq.trans ?_ (Band.top_v E (parallel E x x') (parallel E y y') (next_read E p x y h)).symm
  apply Band.top_congr
  · rw [read_mul,mix,ite_eq_right h]
  rw [read_mul,mix,ite_eq_right h]

end Model
end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
