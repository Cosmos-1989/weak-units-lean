module
public import WeakUnits.BinaryTwoCriterion

@[expose] public section

/-! # Strict selectors in dimension two expressed entirely on cells -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < 4} {j : d+1 < 4}
noncomputable section

structure Choice2 (h : d < 4) (j : d+1 < 4) (x : A.X a) (K : Layer L.next) where
  arrows : Step (selectObj x).next (Words d) L
  cells : Step arrows.next (indiscrete (Words d).next) K
  units : ∀ b (t : (Words d).X b), Acts L ⟨d,h⟩ rfl
    (Adjacent K ⟨d+1,j⟩ rfl (fun _ => Eq)) (a := a) (x := x) (arrows.val b t)
  loops : ∀ b (t : (Words d).X b), Acts K ⟨d+1,j⟩ rfl (fun _ => Eq)
    (a := bd x x) (x := arrows.val b t) (cells.val (bd t t) ())

variable {F : FamilyOf (n := 2) (extend h (extend j (Native.constant K (site 0))))}
  {k : ProductCompatible (down (down F))}
  (u : LayerTest (n := 0) (down F) k) (v : LayerTest (n := 1) F u.products)

def choose2 (x : A.X a) : Choice2 h j x K where
  arrows := firstStep u v x
  cells := lastStep u v x
  units := by
    intro b t
    rw [← adjacent_last (down F) u.correct]
    apply all_words h (firstStep u v x) _ t
    intro r
    exact (point_acts (F := F) (R' := Related (down F)) rfl (firstCell u v x)).mp
      (first_is_unit u v x)
  loops _ t := (ids u x (v.closed a)).on_identity (reduction u (v.closed a) (first_weak u v x))
    (cancel u (v.closed a) (first_weak u v x)) t ()

namespace Choice2
variable (r : Choice2 h j x K)

include u v in
theorem preserves :
    Labels.Preserves (n := 2) (Binary.action2 h j r.cells) (J₂ h j) F := by
  refine lift_preserves v.marks (lift_preserves u.marks (fun _ i => Fin.elim0 i) ?_)
    (all_word_marks (F := F) _ ?_)
  · intro b q _
    unfold IsIdentity
    rw [ground_eq]
    exact r.loops b q
  intro b
  rw [adjacent_last (down F) u.correct]
  exact r.units b _

def marked : Marking.Hom (J₂ h j ()) (F a) := arrowAt (r.preserves u v) ()

theorem picks : ((r.marked u v).map.val (theta 2).pt).app (m := 0) (point₂Obj j) =
    String.point (extend j (Native.constant K (site 0))) x :=
  String.point_map (a := ()) (String.extendMap (topMap r.cells) j) ()

end Choice2

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
