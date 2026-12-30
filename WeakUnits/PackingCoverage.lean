module
public import WeakUnits.PackingTheorem
public import WeakUnits.ShiftedMarkings

@[expose] public section

/-! # The coverage condition is preserved when adding one dimension of operations -/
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
def labels {Y : ∀ a, C a → Pre (theta n)} (p : ∀ a, Recognition.Family (V a) (Y a)) :
    Recognition.Family R.obj (fun a => Y a (s a)) :=
  fun a => (R.iso.forward a).seq (p a (s a))

def Transfers : Prop := ∀ {Y : ∀ a, C a → Pre (theta n)}
    (p : ∀ a, Recognition.Family (V a) (Y a)), (∀ a, Covers (V a) (p a)) →
      Covers R.obj (labels R p)

variable (P : Data S (towers k L U) s) (h : d < w) (Q : Realizes (system (inner P)))
    {Z : ∀ a, C a → Pre (theta (n+1))}
    (p : ∀ a, Recognition.Family (towers k L U a) (Z a))

theorem inner_bead (a : (layer P).Ends) (t : (theta n).Obj) (u : (Q.obj.system.atShape t).X a) :
    (build P h Q).iso.to (susp t) a.wall (String.bead (N := Q.obj.system) u) =
      bead P (Q.iso.to t a u) := by
  apply String.ext (N := (U a.wall).system) (a := s a.wall) (X := susp t)
  · intro j l
    cases j <;> rfl
  · intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem transferred :
    individual (labels (build P h Q) p) =
      labels Q (fun a => individual (p a.wall)) := by
  funext a
  apply Mor.ext
  intro t m u
  apply Subtype.ext
  exact congrArg (((p a.wall (s a.wall)).val (susp t)).app (m := m))
    (inner_bead P h Q a t u)

theorem step_transfers (m : Transfers Q) : Transfers (build P h Q) := by
  intro Z p g
  refine ⟨fun a => (g a).1 (s a),?_⟩
  have z := m (fun a => individual (p a.wall)) (fun a => (g a.wall).2)
  rw [← transferred P h Q p] at z
  exact z

end
end WeakUnits.Cells.Native.Pack
