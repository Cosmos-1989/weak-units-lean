module
public import Geometry.ChangingRightAdjoints

@[expose] public section

/-! # Fibrant values and composition of the diagonal comparison adjunctions -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory HomotopicalAlgebra
noncomputable section
universe v w u t
variable {A : Type u} {B : Type t} [Category.{v} A] [Category.{w} B]
  [ModelCategory A] [ModelCategory B] {L : A ⥤ B} {R S : B ⥤ A}

open Limits

theorem QuillenEquivalence.fibrant {a : L ⊣ R} (h : QuillenEquivalence a)
    {Y : B} (k : IsFibrant Y) : IsFibrant (R.obj Y) := by
  let := a.isRightAdjoint
  exact (isFibrant_iff_of_isTerminal (R.map (terminal.from Y))
    (IsTerminal.isTerminalObj R _ terminalIsTerminal)).mpr (h.right _ k)

theorem QuillenEquivalence.on_fibrant {a : L ⊣ R} (h : QuillenEquivalence a)
    {Y Z : B} (f : Y ⟶ Z) (k : IsFibrant Y) (l : IsFibrant Z) :
    WeakEquivalence f ↔ WeakEquivalence (R.map f) := by
  have u := h.counit k
  have v := h.counit l
  rw [h.weak (R.map f)]
  have t : L.map (R.map f) ≫ a.counit.app Z = a.counit.app Y ≫ f := a.counit.naturality f
  exact ⟨fun _ => weakEquivalence_of_postcomp_of_fac t,
    fun _ => weakEquivalence_of_precomp_of_fac t.symm⟩

theorem QuillenEquivalence.comp {E : Type*} [Category* E] [ModelCategory E]
    {L' : B ⥤ E} {R' : E ⥤ B} {a : L ⊣ R} {b : L' ⊣ R'}
    (h : QuillenEquivalence a) (k : QuillenEquivalence b) : QuillenEquivalence (a.comp b) := by
  apply of_left
  · exact fun f l => k.left _ (h.left f l)
  · exact fun f => (h.weak f).trans (k.weak _)
  intro X Y l f
  rw [Adjunction.comp_homEquiv]
  exact (k.test l f).trans (h.test (k.fibrant l) _)

end
end WeakUnits.Geometry.Sites.Rectangular
