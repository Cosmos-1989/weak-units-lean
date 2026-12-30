module
public import WeakUnits.VisibleEvaluation

@[expose] public section

/-! # The entire mapping space, detected only by the component images of shape operators -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff HEquiv)
variable {n : Nat} {P : Space (site n)} {X Z : Pre (theta n)}
    {A : Marking (Disks.globes n) P} {q : Mor P (restrict (site n) X)}
theorem selected (s : Assembly.succeeds A q) (k : Outer.CompleteSegal Z)
    (r : (P.maps (restrict (site n) Z)).obj 0) :
    (A.valid Z).has r ↔ Keeps q r := by
  obtain ⟨m,j⟩ := s
  refine ⟨fun e => ?_,valid_of_keeps m⟩
  obtain ⟨b,d⟩ := (j Z k).onto ⟨r,e⟩
  exact keeps_of_factor b (congrArg (A.valid Z).incl.components d)

theorem selected_all (s : Assembly.succeeds A q) (k : Outer.CompleteSegal Z)
    {m : Nat} (r : (P.maps (restrict (site n) Z)).obj m) :
    (A.valid Z).has r ↔ ∀ j : Fin (m+1),
      Keeps q ((P.maps (restrict (site n) Z)).act (Pasting.Arrow.pick j) r) := by
  constructor
  · exact fun t j => (selected s k _).mp ((A.valid Z).stable _ t)
  intro h
  exact A.components ((P.maps (restrict (site n) Z)).quotient.natural
    (Pasting.Arrow.pick (0 : Fin (m+1))) r) ((selected s k _).mpr (h 0))

/-- The equivalence onto a full collection of components is required in all
simplicial degrees and for every complete target, with no truncation of the latter. -/
def Universal (q : Mor P (restrict (site n) X)) :=
  ∀ Z : Pre (theta n), Theta.Direct.Segal Z → Theta.Direct.Axes n Z →
    ∃ (L : Pasting.Simp) (i : Pasting.Map L (P.maps (restrict (site n) Z))),
      (∀ m, Function.Injective (@i.app m)) ∧
      (∀ {m} (r : (P.maps (restrict (site n) Z)).obj m),
        (∃ b, i.app b = r) ↔ ∀ j : Fin (m+1), Keeps q
          ((P.maps (restrict (site n) Z)).act (Pasting.Arrow.pick j) r)) ∧
      ∃ f : Pasting.Map (X.maps Z) L, HEquiv f ∧
        ∀ {m} (t : (X.maps Z).obj m), i.app (f.app t) = (Realization.pre q Z).app t

theorem universal (s : Assembly.succeeds A q) : Universal q := by
  intro Z k l
  have c := (Theta.Direct.complete_iff Z).mp ⟨k,l⟩
  obtain ⟨m,j⟩ := s
  refine ⟨_,(A.valid Z).incl,fun _ _ _ e => Subtype.ext e,?_,_,j Z c,fun _ => rfl⟩
  intro d r
  rw [← selected_all (q := q) (A := A) ⟨m,j⟩ c]
  exact ⟨by rintro ⟨b,rfl⟩; exact b.property,fun b => ⟨⟨r,b⟩,rfl⟩⟩

end
end WeakUnits.Cells.Native.Recognition.Visible
