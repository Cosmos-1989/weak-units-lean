module
public import WeakUnits.KanUnitTransport

@[expose] public section

/-! # Independence of the ordinary positive left Kan extension -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject KanTest)
noncomputable section
variable {n : Nat}
namespace Grid
variable {C : Cat} {W : Wide C}
variable {L M : Space W → Pre C} {η : ∀ P, Mor P (restrict W (L P))}
    {ι : ∀ P, Mor P (restrict W (M P))}
theorem LeftKan.transfer (k : LeftKan W L η) (l : LeftKan W M ι)
    (h : Preserves W L η) : Preserves W M ι := by
  obtain ⟨u⟩ := k.comparison l
  intro P Q a b e
  obtain ⟨s,t⟩ := h P Q a _ (u.conjugate a b e)
  constructor
  · intro m x d v w p
    apply u.inj P x d
    apply s m x d
    change ((u.from' Q).val x).app ((b.val x).app
      (((u.from' P).val x).thenMap ((u.to P).val x) |>.app v)) =
      ((u.from' Q).val x).app ((b.val x).app
      (((u.from' P).val x).thenMap ((u.to P).val x) |>.app w))
    rw [u.second_map]
    exact congrArg (fun z => ((u.from' Q).val x).app z) p
  intro m x
  exact KanTest.cancel_left (u.forward P x)
    (KanTest.cancel_right (u.backward Q x) (t m x))

/-- No choice of a particular left extension or of its action on
natural transformations occurs in the hypotheses. -/
theorem any_extension (n : Nat) (L : Space (standard n).ambient → Pre (theta n))
    (η : ∀ P, Mor P (restrict (standard n).ambient (L P))) :
    LeftKan (standard n).ambient L η → Preserves (standard n).ambient L η := by
  obtain ⟨_,_,k,h⟩ := lemma_7_3 n
  exact fun l => k.transfer l h

end Grid
end
end WeakUnits.Theta.Positive.PureSite.Direct
