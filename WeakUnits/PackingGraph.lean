module
public import WeakUnits.PackingInterchange

@[expose] public section

/-! # The two sorts of operations have a single-valued graph on every composable pair -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
variable (P : Data S (towers k L U) s) {X Y : Shape (theta n)} {t u : (theta n).Obj}
/-- The output boundary is an index so that determinism can also be used before
identifying the two presentations of an iterated boundary. -/
inductive Graph (P : Data S (towers k L U) s) (t : (theta n).Obj) (i : Fin w) :
    {A B C : (layer P).Ends} → label P t A → label P t B → label P t C → Prop where
  | low {a b c : B} (p : S.P i a b c) {x x' : (layer P).X a} {y y' : (layer P).X b}
      (l : label P t (bd x x')) (m : label P t (bd y y')) :
      Graph P t i l m (lower P p l m)
  | top (hi : i.val = d) {a : B} {x y z : (layer P).X a}
      (l : label P t (bd x y)) (m : label P t (bd y z)) :
      Graph P t i l m (higher P l m)

variable {A D E F : (layer P).Ends}

theorem functional {l : label P t A} {m : label P t D} {u : label P t E} {v : label P t F}
    (r : Graph P t i l m u) (z : Graph P t i l m v) : HEq u v := by
  cases r with
  | low p =>
    cases z with
    | low q => cases S.unique p q; rfl
    | top e => exact (Nat.ne_of_lt (S.below p) e).elim
  | top e =>
    cases z with
    | low p => exact (Nat.ne_of_lt (S.below p) e).elim
    | top => rfl

theorem exists_op (p : (layer P).next.P i A D E) (x : label P t A) (y : label P t D) :
    ∃ z : label P t E, Graph P t i x y z := by
  cases p with
  | low p => exact ⟨_,.low p x y⟩
  | top e => exact ⟨_,.top e x y⟩

def combine (p : (layer P).next.P i A D E) (x : label P t A) (y : label P t D) : label P t E :=
  (exists_op P p x y).choose

theorem graph (p : (layer P).next.P i A D E) (x : label P t A) (y : label P t D) :
    Graph P t i x y (combine P p x y) := (exists_op P p x y).choose_spec

end
end WeakUnits.Cells.Native.Pack
