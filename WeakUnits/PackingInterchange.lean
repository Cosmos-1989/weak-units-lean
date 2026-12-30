module
public import WeakUnits.PackingColumns

@[expose] public section

/-! # The interchange law with the new direction is forced by the long binary face -/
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
variable (p : S.P i a b c)
    (l : label P t (bd x x')) (r : label P t (bd x' x''))
    (m : label P t (bd y y')) (o : label P t (bd y' y''))
theorem binary_product :
    product P p (binary P l r) (binary P m o) =
      binary P (lower P p l m) (lower P p r o) := by
  apply String.ext
  · intro j a
    rw [at_vertex]
    match j with
    | 0 => rfl
    | 1 => rfl
    | _+2 => rfl
  intro j
  refine (component P p _ _ j).trans ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  refine Fin.cases ?_ (fun i => Fin.elim0 i) i
  rfl

open Family.Mark (positive_leg)
theorem outside :
    (binary P l r).along k (Strings.leg t .out) (positive_leg (site n) _ _) =
      bead P (higher P l r) :=
  String.outside (N := (U a).system) (a := s a) l r k

theorem interchange :
    lower P p (higher P l r) (higher P m o) =
      higher P (lower P p l m) (lower P p r o) := by
  apply bead_inj P
  have e := natural P p (binary P l r) (binary P m o) _ (positive_leg (site n) t .out)
  erw [binary_product, outside, outside, outside, lower_bead] at e
  exact e.symm

end
end WeakUnits.Cells.Native.Pack
