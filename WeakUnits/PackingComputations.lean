module
public import WeakUnits.PackingGraph

@[expose] public section

/-! # The two evaluation rules for the reconstructed lower layer -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
variable (P : Data S (towers k L U) s) {X Y : Shape (theta n)} {t u : (theta n).Obj}
variable {A D E F G H I J K : (layer P).Ends}
theorem project (p : (layer P).next.P i A D E) (l : i.val < d) :
    S.P i A.wall D.wall E.wall := by
  cases p with
  | low q => exact q
  | top hi => exact (Nat.ne_of_lt l hi).elim

theorem via_beads (p : (layer P).next.P i A D E) (l : i.val < d)
    (u : label P t A) (v : label P t D) :
    bead P (combine P p u v) = product P (project P p l) (bead P u) (bead P v) := by
  cases p with
  | low q =>
    have e := eq_of_heq (functional P (graph P (Layer.Join.low q _ _ _ _) u v)
      (.low q u v))
    exact (congrArg (bead P) e).trans (lower_bead P q u v).symm
  | top hi => exact (Nat.ne_of_lt l hi).elim

theorem low_rule (p : S.P i a b c) {x x' : (layer P).X a} {y y' : (layer P).X b}
    (u : label P t (bd x x')) (v : label P t (bd y y')) :
    combine P (low p x x' y y') u v = lower P p u v :=
  eq_of_heq (functional P (graph P _ _ _) (Graph.low p u v))

theorem top_rule (hi : i.val = d) {x y z : (layer P).X a}
    (l : label P t (bd x y)) (r : label P t (bd y z)) :
    combine P (i := i) (Layer.Join.top hi x y z) l r = higher P l r :=
  eq_of_heq (functional P (graph P _ _ _) (Graph.top hi l r))

end
end WeakUnits.Cells.Native.Pack
