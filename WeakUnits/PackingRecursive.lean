module
public import WeakUnits.PackingCoverage

@[expose] public section

/-! # The assembled tower inherits recursive admissibility and exactly the given weak-unit markings -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
open Recognition (Family Covers Recognized recognize)
open Labels.Joint (individual)
variable {V : ∀ a, Tower v (T a) n} {D : Data S V s} (R : Realizes (system D))
theorem exists_transfer {V : ∀ a, Tower v (T a) n} (D : Data S V s)
    (b : d+n ≤ w) (c : e+n ≤ v) : ∃ R : Realizes (system D), Transfers R := by
  induction n generalizing B C e d with
  | zero =>
    have g : (fun a => Tower.last (V a).layer) = V := funext fun a => (V a).at_zero
    revert D
    rw [← g]
    intro D
    exact ⟨bottom D,fun _ k a => k a (s a)⟩
  | succ n ih =>
    have k : e < v := by omega
    have g : towers k (fun a => (V a).layer) (fun a => (V a).tail) = V :=
      funext fun a => (V a).rebuild
    revert D
    rw [← g]
    intro D
    obtain ⟨R,m⟩ := ih (inner D) (by omega) (by omega)
    exact ⟨build D (by omega) R,step_transfers D (by omega) R m⟩

variable (tr : Transfers R) (r : ∀ a, (V a).Recursive)

include tr r in
theorem recognized : Recognized R.obj (labels R (fun a => (V a).label)) :=
  recognize (fun a => (V a).complete (s a)) (fun a => Recognition.truncated (r a) (s a))
    (tr (fun a => (V a).label) (fun a => Recognition.canonical (r a)))

include tr r in
theorem marks (a : B) (i : Fin n)
    (t : (R.obj.system.atShape ((Disks.globes n).upper i)).X a) :
    (R.obj.marks a).has i t ↔ ((V a).marks (s a)).has i (R.iso.to _ a t) :=
  ((recognized R tr r).marks a i t).trans
    ((Shift.fixed R.iso a (Disks.pair n i) ((V a).label (s a)) t).trans
      ((recognize (V a).complete (Recognition.truncated (r a))
        (Recognition.canonical (r a))).marks _ i _).symm)

end
end WeakUnits.Cells.Native.Pack
