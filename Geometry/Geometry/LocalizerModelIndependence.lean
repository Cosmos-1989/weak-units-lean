module
public import Geometry.LocalizerComparisonCriterion
public import Geometry.ContravariantLocalization

@[expose] public section

/-! # Invariance under replacing both quasicategorical localizations -/

namespace WeakUnits.Geometry.DiagramCriterion.Native
open CategoryTheory Categories
open SimplicialHo (Inverses)
noncomputable section
universe v
variable {A B : Type 1} [Category.{0} A] [Category.{0} B]
    {W : MorphismProperty A} {V : MorphismProperty B}
    {J : Type v} [Category.{0} J] {P : MorphismProperty J}
    {F : LocalizerMorphism W V} {G : LocalizerMorphism V W}
open Joyal.Nerves (data bundle)
open SimplicialHo (Related)
variable {X Y : SSet.{1}} {i : nerve A ⟶ X} {j : nerve B ⟶ Y}

def Matches (F : LocalizerMorphism W V) (i : nerve A ⟶ X) (j : nerve B ⟶ Y) (p : X ⟶ Y) :=
  Related (i ≫ p) (nerveMap F.functor ≫ j)

theorem reindex (a : Universal W i) :
    Universal (weak (data W)) ((bundle W).inv ≫ i) :=
  universal_iff.mpr (Joyal.Reversal.pre_iso (universal_iff.mp a) (bundle W).symm)

theorem matches_iff {p : X ⟶ Y} :
    Matches F i j p ↔
      Extends (convert F) ((bundle W).inv ≫ i) ((bundle V).inv ≫ j) p :=
  ⟨fun h => Joyal.related_pre h (bundle W).inv,fun h => Joyal.related_pre h (bundle W).hom⟩

/-- Choose any two localization maps, with no cofibration requirement.
Both lifts exist, are unique up to an invertible transformation, and
the composites of any two lifts are equivalent to the identities. -/
theorem arbitrary_models [W.IsMultiplicative] [V.IsMultiplicative]
    (h : DiagramTest F G) (a : Universal W i) (b : Universal V j) :
    (∃ p, Matches F i j p) ∧ (∃ q, Matches G j i q) ∧
    (∀ {p p'}, Matches F i j p → Matches F i j p' → Related p p') ∧
    (∀ {q q'}, Matches G j i q → Matches G j i q' → Related q q') ∧
    ∀ {p q}, Matches F i j p → Matches G j i q → Inverses p q := by
  have k := Localization.compared (Strings.both (localizedPair h))
  have t := k.in_models (universal_iff.mp (reindex a)) (universal_iff.mp (reindex b))
  obtain ⟨p,hp⟩ := t.forward.exists_map
  obtain ⟨q,hq⟩ := t.backward.exists_map
  exact ⟨⟨p,matches_iff.mpr hp⟩,⟨q,matches_iff.mpr hq⟩,
    fun e f => t.forward.unique (matches_iff.mp e) (matches_iff.mp f),
    fun e f => t.backward.unique (matches_iff.mp e) (matches_iff.mp f),
    fun e f => (t.compare (matches_iff.mp e) (matches_iff.mp f)).1.toInverses⟩

end
end WeakUnits.Geometry.DiagramCriterion.Native
