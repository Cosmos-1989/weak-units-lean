module
public import WeakUnits.PackingStrings

@[expose] public section

/-! # Assembling the next tower and its product-preserving isomorphism of positive nerves -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
variable (P : Data S (towers k L U) s) {X Y : Shape (theta n)} {t u : (theta n).Obj}
variable (h : d < w)

def reindex : Shift.Compare (same S) (extend h (system (inner P))) (system P) where
  to _ _ := unpack P
  inv _ _ := repack P
  left _ _ _ := rfl
  right _ _ _ := rfl
  natural g l r := along P h r g l
  mult p r z := mult P p r z

def trans {N M K : System S (site n)} (r : Shift.Compare (same S) N M)
    (s : Shift.Compare (same S) M K) : Shift.Compare (same S) N K where
  to x a u := s.to x a (r.to x a u)
  inv x a u := r.inv x a (s.inv x a u)
  left x a u := (congrArg (r.inv x a) (s.left _ _ _)).trans (r.left _ _ _)
  right x a u := (congrArg (s.to x a) (r.right _ _ _)).trans (s.right _ _ _)
  natural := by
    intro x y a g l t
    exact (congrArg (s.to x a) (r.natural g l t)).trans (s.natural g l _)
  mult := by
    intro x i a b c p t u
    exact (congrArg (s.to x c) (r.mult p t u)).trans (s.mult p _ _)

def build (R : Realizes (system (inner P))) : Realizes (system P) where
  obj := Tower.step h (layer P) R.obj
  iso := trans (Shift.Compare.step (f := same S) (L := layer P)
    (N := R.obj.system) (M := system (inner P)) R.iso h h) (reindex P h)

end
end WeakUnits.Cells.Native.Pack
