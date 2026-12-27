module
public import Geometry.EndpointSpace
public import WeakUnits.GlobularRecognition

@[expose] public section

/-! # Component tests on realized positive diagrams -/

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

section
variable {E : B → Positive.Space (site n)} {M : System S (site n)}
    (q : ∀ a, Mor (M.space a) (E a))

def send (a : B) (t : (M.atShape (theta n).pt).X a) :
    ZerothHomotopy (space ((E a).obj (theta n).pt)) :=
  .mk (vertex _ (PositiveFamily.label q a t))

theorem send_class (a : B) (t) :
    homeomorphism _ (send q a t) =
      ((E a).obj (theta n).pt).cls (PositiveFamily.label q a t) :=
  at_vertex _

theorem hits : (∀ a, Function.Surjective (send q a)) ↔ PositiveFamily.Hits q := by
  constructor
  · intro h a y
    obtain ⟨x,e⟩ := h a (.mk (vertex _ y))
    exact ⟨x,(send_class q a x).symm.trans
      ((congrArg (homeomorphism _) e).trans (at_vertex y))⟩
  intro h a y
  obtain ⟨b,p⟩ := Quotient.exists_rep (homeomorphism _ y)
  obtain ⟨x,e⟩ := h a b
  exact ⟨x,(homeomorphism _).injective ((send_class q a x).trans (e.trans p))⟩

theorem separates : (∀ a, Function.Injective (send q a)) ↔ PositiveFamily.Separates q := by
  constructor
  · intro h a x y e
    exact h a ((homeomorphism _).injective
      ((send_class q a x).trans (e.trans (send_class q a y).symm)))
  intro h a x y e
  exact h a ((send_class q a x).symm.trans
    ((congrArg (homeomorphism _) e).trans (send_class q a y)))

theorem classifies : (∀ a, Function.Bijective (send q a)) ↔
    PositiveFamily.Hits q ∧ PositiveFamily.Separates q := by
  rw [← hits,← separates]
  exact ⟨fun h => ⟨fun a => (h a).2,fun a => (h a).1⟩,fun h a => ⟨h.2 a,h.1 a⟩⟩
end

open PositiveFamily (LabelsAt onHom)

def test {B : Type} {d n : ℕ} {S : Signature B d w} (U : Tower w S n)
    {E : B → Positive.Space (site n)} (q : LabelsAt U E) : Prop :=
  match B, d, n, S, U, E, q with
  | _, _, _, _, .last _, _, q => ∀ a, Function.Bijective (send q a)
  | _, _, _, _, .step _ _ V, _, q => (∀ a, Function.Surjective (send q a)) ∧ test V (onHom q)

theorem test_iff (U : Tower w S n) {E : B → Positive.Space (site n)} (q : LabelsAt U E) :
    test U q ↔ PositiveFamily.Test U q := by
  induction U with
  | last L => exact classifies q
  | step h A U ih => exact and_congr (hits q) (ih (onHom q))

end RecognitionTest
end
end WeakUnits.Geometry
