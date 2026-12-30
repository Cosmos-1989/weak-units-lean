module
public import WeakUnits.PackingLayer

@[expose] public section

/-! # Products of one-column diagrams determine the lower operations with the prescribed endpoints -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
variable (P : Data S (towers k L U) s) {X Y : Shape (theta n)} {t u : (theta n).Obj}
variable {x x' x'' : (layer P).X a} {y y' y'' : (layer P).X b}
theorem product_edge (p : S.P i a b c) (l : label P t (bd x x')) (r : label P t (bd y y')) :
    ∃ v : label P t (bd (A := layer P) (a := c) (op P p x y) (op P p x' y')),
      bead P v = product P p (bead P l) (bead P r) := by
  obtain ⟨u,v,m,e⟩ := String.as_bead (N := (U c).system) (x := t)
    (product P p (bead P l) (bead P r))
  have a₀ : u = op P p x y :=
    (congrArg (fun z => z.node 0 (Nat.zero_le _)) e).trans
      (at_vertex P p (bead P l) (bead P r) 0 (Nat.zero_le _))
  have a₁ : v = op P p x' y' :=
    (congrArg (fun z => z.node 1 (Nat.le_refl _)) e).trans
      (at_vertex P p (bead P l) (bead P r) 1 (Nat.le_refl _))
  subst u v
  exact ⟨m,e⟩

def lower (p : S.P i a b c) (l : label P t (bd x x')) (r : label P t (bd y y')) :
    label P t (bd (A := layer P) (a := c) (op P p x y) (op P p x' y')) :=
  (product_edge P p l r).choose

theorem lower_bead (p : S.P i a b c) (l : label P t (bd x x')) (r : label P t (bd y y')) :
    product P p (bead P l) (bead P r) = bead P (lower P p l r) :=
  (product_edge P p l r).choose_spec.symm

def higher (l : label P t (bd x x')) (r : label P t (bd x' x'')) : label P t (bd x x'') :=
  ((U a).system.atShape t).op (high (A := L a) (a := s a) k x x' x'') l r

end
end WeakUnits.Cells.Native.Pack
