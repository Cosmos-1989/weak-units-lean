module
public import Geometry.PositiveEndpoints

@[expose] public section

/-! # Testing each prescribed boundary at its own dimension -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

open Theta.Strings Theta.Collapse.Wreath
open Cells Cells.Native Cells.Native.Recognition
namespace RecognitionTest
variable {B : Type} {n d w : ℕ} {S : Signature B d w}

open PositiveFamily (LabelsAt onHom)

/-- At each ordered pair of labelled endpoints, take path components
inside the simultaneous fibre of the two continuous face maps. Only
the final layer requires injectivity. -/
def boundaries {B : Type} {d n : ℕ} {S : Signature B d w}
    (U : Tower w S n) {E : B → Positive.Space (site n)} (q : LabelsAt U E) : Prop :=
  match B, d, n, S, U, E, q with
  | _, _, _, _, .last _, _, _ => True
  | _, _, n+1, _, .step _ _ V, _, q =>
    (∀ b, Function.Surjective (inFibre q b)) ∧
    (n = 0 → ∀ b, Function.Injective (inFibre q b)) ∧ boundaries V (onHom q)

variable (U : Tower w S n) {E : B → Positive.Space (site n)} (q : LabelsAt U E)

def covers : Prop :=
  (∀ a, Function.Surjective (send q a)) ∧
    (n = 0 → ∀ a, Function.Injective (send q a)) ∧ boundaries U q

theorem covers_iff : covers U q ↔ test U q := by
  induction U with
  | last L =>
    constructor
    · exact fun k a => ⟨k.2.1 rfl a,k.1 a⟩
    exact fun k => ⟨fun a => (k a).2,fun _ a => (k a).1,True.intro⟩
  | step h A U ih =>
    rw [test,← ih (onHom q)]
    unfold covers
    rw [boundaries]
    constructor
    · rintro ⟨a,_,b,c,d⟩
      exact ⟨a,fun x => (onto_fibre q x).mp (b x),
        fun e x => (one_fibre q x).mp (c e x),d⟩
    rintro ⟨a,b,c,d⟩
    exact ⟨a,fun e => False.elim (Nat.succ_ne_zero _ e),fun x => (onto_fibre q x).mpr (b x),
      fun e x => (one_fibre q x).mpr (c e x),d⟩

theorem criteria : covers U q ↔ PositiveFamily.Test U q :=
  (covers_iff U q).trans (test_iff U q)

theorem zero {S : Signature B d w} (U : Tower w S 0)
    {E : B → Positive.Space (site 0)} (q : LabelsAt U E) :
    covers U q ↔ ∀ a, Function.Bijective (send q a) := by
  rw [covers_iff]
  cases U
  rfl

end RecognitionTest
end
end WeakUnits.Geometry
