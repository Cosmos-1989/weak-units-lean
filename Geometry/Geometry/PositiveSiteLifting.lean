module
public import Geometry.InertSegalCriterion
public import Geometry.RestrictFibrant

@[expose] public section

/-! # Injective fibrancy of a single simplicial presheaf on the unaugmented positive site -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)

def Injective (F : PositiveDiagram W) : Prop :=
  ∀ {A B : PositiveDiagram W} (i : A ⟶ B), Mono i →
    (∀ x, Small.weak (i.app x)) → ∀ p : A ⟶ F, ∃ q : B ⟶ F, i ≫ q = p

theorem inj_iff (F : PositiveDiagram W) : Injective F ↔ Positive.Fibrant (readPositive F) := by
  constructor
  · intro h A B i m w p
    have t : Mono (positiveMap i) := by
      apply (NatTrans.mono_iff_mono_app _).mpr
      intro x
      apply (NatTrans.mono_iff_mono_app _).mpr
      intro n
      exact (mono_iff_injective _).mpr (m x.unop n.unop.len)
    obtain ⟨q,e⟩ := h (positiveMap i) t
      (fun x => (Small.weak_iff _).mpr (Pasting.KanTest.of_extension (m x.unop) (w x.unop)))
      (positiveHom (positive A) F p)
    exact ⟨readPositiveMap q,congrArg readPositiveMap e⟩
  intro h A B i m w p
  have a (x : C.Obj) (n : ℕ) : Function.Injective (@((readPositiveMap i).val x).app n) :=
    (mono_iff_injective ((i.app (op x)).app (op ⦋n⦌))).mp inferInstance
  obtain ⟨q,e⟩ := h (readPositiveMap i) a
    (fun x => Pasting.KanTest.vertical ((Small.weak_iff _).mp (w (op x))) (a x))
    (readPositiveMap p)
  exact ⟨positiveHom B F q,(positiveHom A F).symm.injective e⟩

theorem pure_test (F : PositiveDiagram (PureSite.arrows d)) (h : Injective F) :
    Right.pureSegal F ↔
      SegalFibrant (PureSite.system d) (Augmented.presheaf (readPositive F)) :=
  pure_iff F ((inj_iff F).mp h)

end Inert
end
end WeakUnits.Geometry.Sites
