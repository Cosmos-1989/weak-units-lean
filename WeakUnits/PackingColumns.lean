module
public import WeakUnits.PackingBeads

@[expose] public section

/-! # The product of any two strings acts column by column -/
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
def slot (x : Row U s a X) (j : Fin X.len) : (layer P).Ends :=
  bd (A := layer P) (a := a) (x.node j.val (Nat.le_of_lt j.isLt)) (x.node (j.val+1) j.isLt)

theorem column (p : S.P i a b c) (r : Row U s a X) (z : Row U s b X) (j : Fin X.len) :
    String.bead (N := (U c).system) ((product P p r z).cell j) =
      bead P (lower P p (t := X.slot j)
        (show label P _ (slot P r j) from r.cell j)
        (show label P _ (slot P z j) from z.cell j)) := by
  have e := natural P p r z _ (Boundary.column_mem (site n) X j)
  erw [Decoding.column_value,Decoding.column_value,Decoding.column_value] at e
  exact e.trans (lower_bead P p _ _)

theorem component (p : S.P i a b c) (r : Row U s a X) (z : Row U s b X) (j : Fin X.len) :
    HEq ((product P p r z).cell j) (lower P p (t := X.slot j)
      (show label P _ (slot P r j) from r.cell j)
      (show label P _ (slot P z j) from z.cell j)) := by
  have e := congrArg (String.readBead (U c).system (X.slot j)) (column P p r z j)
  unfold bead at e
  erw [String.decode,String.decode] at e
  exact (Sigma.mk.inj e).2

def binary (l : label P t (bd x x')) (r : label P t (bd x' x'')) : Row U s a (rep t 2) :=
  String.bin (N := (U a).system) (a := s a) (u := x) (v := x') (w := x'') l r

end
end WeakUnits.Cells.Native.Pack
