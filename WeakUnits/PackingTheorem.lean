module
public import WeakUnits.PackingStep

@[expose] public section

/-! # Reassembling an arbitrary family of positive nerves with natural strict products -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
def bottom (D : Data S (fun a => Tower.last (w := v) (L a)) s) :
    Realizes (system D) where
  obj := .last ((system D).atShape ())
  iso := {
    to := fun | .unit, _, u => u
    inv := fun | .unit, _, u => u
    left := fun | .unit, _, _ => rfl
    right := fun | .unit, _, _ => rfl
    natural := by intro x y a g l t; cases x; cases y; rfl
    mult := by intro t i a b c p x y; cases t; rfl }

/-- The widths of the original towers and of the assembled tower may differ. -/
theorem exists_realization {V : ∀ a, Tower v (T a) n} (D : Data S V s)
    (b : d+n ≤ w) (c : e+n ≤ v) : Nonempty (Realizes (system D)) := by
  induction n generalizing B C e d with
  | zero =>
    have g : (fun a => Tower.last (V a).layer) = V := funext fun a => (V a).at_zero
    revert D
    rw [← g]
    intro D
    exact ⟨bottom D⟩
  | succ n ih =>
    have k : e < v := by omega
    have g : towers k (fun a => (V a).layer) (fun a => (V a).tail) = V :=
      funext fun a => (V a).rebuild
    revert D
    rw [← g]
    intro D
    obtain ⟨R⟩ := ih (inner D) (by omega) (by omega)
    exact ⟨build D (by omega) R⟩

end
end WeakUnits.Cells.Native.Pack
