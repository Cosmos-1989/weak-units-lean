module
public import Geometry.LocalizerDiagrams

@[expose] public section

/-! # Recovering marked zigzags from ordinary diagrams -/

namespace WeakUnits.Geometry.DiagramCriterion.Native
open CategoryTheory Categories
open SimplicialHo (Inverses)
noncomputable section
universe v
variable {A B : Type 1} [Category.{0} A] [Category.{0} B]
    {W : MorphismProperty A} {V : MorphismProperty B}
    {J : Type v} [Category.{0} J] {P : MorphismProperty J}
    {F : LocalizerMorphism W V} {G : LocalizerMorphism V W}

/-- Zigzags through ordinary diagrams, tested on their components alone. -/
def Pointwise (W : MorphismProperty A) (u t : J ⥤ A) : Prop :=
  Relation.EqvGen (fun a b : J ⥤ A => ∃ η : a ⟶ b, ∀ x, W (η.app x)) u t

private theorem step [W.HasTwoOutOfThreeProperty] {f g : J ⥤ A}
    (η : f ⟶ g) (h : ∀ x, W (η.app x)) :
    P ≤ W.inverseImage f ↔ P ≤ W.inverseImage g := by
  constructor
  · intro a x y k p
    apply W.of_precomp (η.app x) (g.map k) (h x)
    rw [← η.naturality]
    exact W.comp_mem _ _ (a k p) (h y)
  intro a x y k p
  apply W.of_postcomp (f.map k) (η.app y) (h y)
  rw [η.naturality]
  exact W.comp_mem _ _ (h x) (a k p)

theorem Pointwise.preserves [W.HasTwoOutOfThreeProperty] {f g : J ⥤ A}
    (d : Pointwise W f g) (P : MorphismProperty J) :
    P ≤ W.inverseImage f ↔ P ≤ W.inverseImage g := by
  induction d with
  | rel _ _ h => exact step h.choose h.choose_spec
  | refl => exact Iff.rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem Pointwise.lift [W.HasTwoOutOfThreeProperty] {f g : J ⥤ A}
    (d : Pointwise W f g) (a : P ≤ W.inverseImage f) (b : P ≤ W.inverseImage g) :
    Linked ⟨f,a⟩ ⟨g,b⟩ := by
  induction d with
  | rel _ _ h => exact .rel _ _ h
  | refl => exact .refl _
  | symm _ _ _ t => exact .symm _ _ (t b a)
  | trans x y z xy yz s t =>
    have r := (Pointwise.preserves xy P).mp a
    exact .trans _ _ _ (s a r) (t r b)

/-- With two out of three, intermediate diagrams automatically respect the marks. -/
theorem linked_iff [W.HasTwoOutOfThreeProperty] (u t : LocalizerMorphism P W) :
    Linked u t ↔ Pointwise W u.functor t.functor := by
  constructor
  · intro k
    induction k with
    | rel _ _ e => exact .rel _ _ e
    | refl => exact .refl _
    | symm _ _ _ r => exact .symm _ _ r
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b
  intro h
  exact h.lift u.map t.map

end
end WeakUnits.Geometry.DiagramCriterion.Native
