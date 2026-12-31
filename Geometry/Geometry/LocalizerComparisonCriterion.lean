module
public import Geometry.IntermediateDiagrams

@[expose] public section

/-! # Two-sided localization for morphisms of localizers -/

namespace WeakUnits.Geometry.DiagramCriterion.Native
open CategoryTheory Categories
open SimplicialHo (Inverses)
noncomputable section
universe v
variable {A B : Type 1} [Category.{0} A] [Category.{0} B]
    {W : MorphismProperty A} {V : MorphismProperty B}
    {J : Type v} [Category.{0} J] {P : MorphismProperty J}
    {F : LocalizerMorphism W V} {G : LocalizerMorphism V W}

open Joyal.Nerves (data pack unpack bundle localized unit)
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi)
open Ordinary (LocalizedInverses)
variable [W.IsMultiplicative] [V.IsMultiplicative]

theorem localizedPair (h : DiagramTest F G) :
    LocalizedInverses (convert F) (convert G) :=
  h.converted.localize_multiplicative
    (fun a b => W.comp_mem _ _ a b) (fun a b => V.comp_mem _ _ a b)
    (fun x => W.id_mem x) (fun x => V.id_mem x)

def asCategory (W : MorphismProperty A) : A ≌ Base (data W) :=
  CategoryTheory.Equivalence.mk (pack W) (unpack W) (Iso.refl _) (Iso.refl _)

omit [W.IsMultiplicative] in
theorem onCategories {T : Type*} [Category* T]
    (L : A ⥤ T) [L.IsLocalization W] :
    (unpack W ⋙ L).IsLocalization (weak (data W)) := by
  refine Functor.IsLocalization.of_equivalence_source L W _ _
    (asCategory W) ?_ ?_ (Iso.refl _)
  · exact fun _ _ _ h => (weak (data W)).le_isoClosure _ h
  · exact fun _ _ f h => CategoryTheory.Localization.inverts L W ((unpack W).map f) h

/-- The prescribed functors induce the two directions of the equivalence
in arbitrary ordinary localizations, simultaneously. -/
theorem ordinary {M N : Type*} [Category* M] [Category* N] (h : DiagramTest F G)
    (L : A ⥤ M) (R : B ⥤ N) [L.IsLocalization W] [R.IsLocalization V] :
    ∃ e : M ≌ N, Nonempty (F.functor ⋙ R ≅ L ⋙ e.functor) ∧
      Nonempty (G.functor ⋙ L ≅ R ⋙ e.inverse) := by
  let _ := onCategories (W := W) L
  let _ := onCategories (W := V) R
  obtain ⟨a⟩ := (localizedPair h).adjunction
  obtain ⟨e,⟨l⟩,⟨r⟩⟩ := Categories.paired (unpack W ⋙ L) (unpack V ⋙ R) a
  exact ⟨e,⟨Functor.isoWhiskerLeft (pack W) l⟩,⟨Functor.isoWhiskerLeft (pack V) r⟩⟩

omit [W.IsMultiplicative] [V.IsMultiplicative] in
theorem transport (F : LocalizerMorphism W V) :
    (bundle W).hom ≫ Localization.originalMap (convert F) = nerveMap F.functor ≫ (bundle V).hom := rfl

/-- Both comparisons for two morphisms of localizers in Mathlib. -/
theorem from_localizers (h : DiagramTest F G) :
    (∃ (X Y : SSet.{1}) (i : nerve A ⟶ X) (j : nerve B ⟶ Y) (p : X ⟶ Y) (q : Y ⟶ X),
      Universal W i ∧ Universal V j ∧ i ≫ p = nerveMap F.functor ≫ j ∧
        j ≫ q = nerveMap G.functor ≫ i ∧ Inverses p q) ∧
    ∃ e : W.Localization ≌ V.Localization,
      Nonempty (F.functor ⋙ V.Q ≅ W.Q ⋙ e.functor) ∧
      Nonempty (G.functor ⋙ W.Q ≅ V.Q ⋙ e.inverse) := by
  have a := (Localization.compared (Strings.both (localizedPair h))).localizedComparison
  refine ⟨⟨quasi (data W),quasi (data V),Joyal.Nerves.unit W,Joyal.Nerves.unit V,
    inducedQuasi (convert F),inducedQuasi (convert G),
    universal_iff.mpr (Joyal.Nerves.localization W),
    universal_iff.mpr (Joyal.Nerves.localization V),?_,?_,a.equivalence.toInverses⟩,
    ordinary h W.Q V.Q⟩
  · rw [Joyal.Nerves.unit,Category.assoc,a.square,← Category.assoc,transport,Category.assoc]
    rfl
  rw [Joyal.Nerves.unit,Category.assoc,a.inverse_square,← Category.assoc,transport,Category.assoc]
  rfl

end
end WeakUnits.Geometry.DiagramCriterion.Native
