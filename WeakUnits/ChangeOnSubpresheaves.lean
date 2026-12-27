module
public import WeakUnits.StrictGeneratorChanges

@[expose] public section

/-! # Change of generators relative to the lower skeleton -/

namespace WeakUnits.Cells.Plane.Comparison
open Native Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open Pasting.Arc (atEnd Joins Realizes Rel)
open PathCode Ribbon
noncomputable section
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type} {Y : Pre (siteCat 2)}

namespace StrictInput
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    (a b : StrictInput G R)

abbrev restricted {m} {Z : Pre (siteCat 2)} (D : Part (pureNerve (two G)))
    (l : Scene G Z m) := (select Z (top D)).app l

/-- Lemma 11.1 on any subpresheaf of the free two-dimensional source
containing the generator data. The two new maps can evaluate arbitrary
words in the original target alphabets. Only the left change needs an
explicit equivalence. The right one is forced by the lower square. -/
theorem lemma_11_1 (u : Presents T R) (k : Outer.CompleteSegal T)
    (l : AtThree.Coverage a.label) (r : AtThree.Coverage b.label)
    (t : Subst G a.toStrictSide.letters) (s : Subst G b.toStrictSide.letters)
    (m : a.moves t) {D : Part (pureNerve (two G))} (i : Below (letters₂ G).core D)
    {g h : (space (letters₂ G).core (Presents.lower₂ R)).obj 1}
    (e : restricted (letters₂ G).core a.scene = atEnd g 0)
    (f : restricted (letters₂ G).core b.scene = atEnd g 1)
    (same : (select _ (letters₂ G).letterGlobes.old).app g =
      (select _ (letters₂ G).letterGlobes.old).app h)
    (w : Joins (select _ i) h (restricted D (a.newScene t)) (restricted D (b.newScene s))) :
    Joins (select _ i) g (restricted D a.scene) (restricted D b.scene) := by
  obtain ⟨A⟩ := a.changeRepresentatives u k l t
  obtain ⟨B⟩ := b.changeRepresentatives u k r s
  have y : InjectiveFibrant (Presents.lower₂ R) := u.lower.lower.fibrant
  refine Pasting.Arc.change_generators (c := restricted D (a.newScene t))
    (d := restricted D (b.newScene s)) (select_fib y i) (select_fib y (letters₂ G).letterGlobes.old)
    e f same (A.related_of_slots y ?_) (A.realizes_on y i (top D))
      (B.realizes_on y i (top D)) w
  intro j
  change Rel _ ((Globes.slot (letters₂ G).letterGlobes _ j).app (restricted _ a.scene))
    ((Globes.slot (letters₂ G).letterGlobes _ j).app (restricted _ (a.newScene t)))
  unfold restricted
  rw [Alphabet.slot_at,Alphabet.slot_at]
  exact m j

end StrictInput

end
end WeakUnits.Cells.Plane.Comparison
