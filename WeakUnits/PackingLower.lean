module
public import WeakUnits.PackingLaws

@[expose] public section

/-! # The two operations and all restriction maps define the data one level lower -/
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
def act (g : (theta n).hom u t) (l : (site n).has g) (x : label P t A) : label P u A :=
  ((U A.wall).system.pull g l).val (wall P A) x

theorem bead_act (g : (theta n).hom u t) (l : (site n).has g) (x : label P t A) :
    (bead P x).along k (Strings.up g) (up_mem l) = bead P (act P g l x) :=
  String.up k x g l

theorem act_product (p : (layer P).next.P i A D E)
    (g : (theta n).hom u t) (l : (site n).has g) (x : label P t A) (y : label P t D) :
    act P g l (combine P p x y) = combine P p (act P g l x) (act P g l y) := by
  cases p with
  | low q =>
    apply bead_inj P
    erw [← bead_act,via_beads P _ (S.below q),natural,bead_act,bead_act,via_beads P _ (S.below q)]
  | @top hi a x₀ x₁ x₂ =>
    erw [top_rule P hi,top_rule P hi]
    exact ((U a).system.pull g l).mult (high (A := L a) (a := s a) k x₀ x₁ x₂) x y

abbrev tails (z : (layer P).Ends) := U z.wall

def inner : Data (layer P).next (tails P) (wall P) where
  op _ := combine P
  laws _ := ⟨assoc P,rectangle P⟩
  natural := act_product P

end
end WeakUnits.Cells.Native.Pack
