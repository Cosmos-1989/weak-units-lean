module
public import WeakUnits.RectangularDensityTest
public import WeakUnits.PositiveWeakMaps
public import WeakUnits.PositiveNormalForms
public import WeakUnits.PositiveExtension

@[expose] public section

/-! # The ordinary and derived positive left Kan extension on the same tree site -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
open Pasting (HEquiv KanObject KanTest)
noncomputable section
variable {n : Nat}
namespace Grid
variable {C : Cat} {W : Wide C}
def LeftKan (W : Wide C) (L : Space W → Pre C) (η : ∀ P, Mor P (restrict W (L P))) :=
  ∀ (P : Space W) (T : Pre C) (a : Mor P (restrict W T)),
    ∃ b : Transform (L P) T, (η P).seq (arrow W b) = a ∧
      ∀ c : Transform (L P) T, (η P).seq (arrow W c) = a → c = b

/-- Weak equivalences are detected by all Kan targets. There is no
fibrancy restriction on either of the two presheaves. -/
def Preserves (W : Wide C) (L : Space W → Pre C) (η : ∀ P, Mor P (restrict W (L P))) :=
  ∀ (P Q : Space W) (a : Mor P Q) (b : Transform (L P) (L Q)),
    (η P).seq (arrow W b) = a.seq (η Q) →
    ((∀ x m, Function.Injective (@(a.val x).app m)) →
      ∀ x m, Function.Injective (@(b.val x).app m)) ∧
    ((∀ x, KanTest (a.val x)) → ∀ x, KanTest (b.val x))

theorem normal_forms (H : Forms W) :
    LeftKan W H.lan H.eta ∧ Preserves W H.lan H.eta := by
  refine ⟨fun _ _ a => H.adjunction a,?_⟩
  intro P Q a b e
  have g : b = H.map a :=
    (H.extend_back b).symm.trans (congrArg H.extend e)
  rw [g]
  exact ⟨H.mono a,H.preserves_weak a⟩

theorem lemma_7_3 (n : Nat) :
    ∃ (L : Space (standard n).ambient → Pre (theta n))
      (η : ∀ P, Mor P (restrict (standard n).ambient (L P))),
      LeftKan (standard n).ambient L η ∧ Preserves (standard n).ambient L η := by
  rw [standard_eq]
  exact ⟨_,_,normal_forms (Forms.thetaForms n)⟩

end Grid
end
end WeakUnits.Theta.Positive.PureSite.Direct
