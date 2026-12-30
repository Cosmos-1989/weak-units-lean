module
public import Geometry.EnrichedSpaceComparisons
public import Geometry.ContravariantLocalization

@[expose] public section

/-! # The comparison on the opposite of the localized source and the localized target -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

open Joyal.Marked (Inverts IsLocalization ExtensionTest boxes)
open Joyal.Nerves (mark)
open Joyal.Reversal (oppositeUnit nerve_localizes nerve_test)
open MonoidalCategory
open SimplicialHo (Related diagrams)
open scoped Simplicial
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {F G : Pairs n ⥤ SSet.{0}}
    {A B T : SSet.{1}} {p : nerve J ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T}
theorem ExactSource.bifunctor [V.ContainsIdentities] [T.Quasicategory]
    (u : ExactSource E V) (a : IsLocalization (mark V) p)
    (b : IsLocalization (mark (targetWeak n)) j) (d : Inverts (mark Small.weak) l) :
    (∃ g : A.op ⊗ B ⟶ T, ∀ {F : Pairs n ⥤ SSet.{0}}, Test F →
      Lifts E F (oppositeUnit p) j l g) ∧
    ∀ {F G : Pairs n ⥤ SSet.{0}} (_ : Test F) (_ : Test G)
      {g h : A.op ⊗ B ⟶ T}, Lifts E F (oppositeUnit p) j l g →
        Lifts E G (oppositeUnit p) j l h → Related g h :=
  ⟨u.common (nerve_localizes a) b d,
    fun {_ _} s t {_ _} => Lifts.compare s t (nerve_localizes a) b d⟩

abbrev Functors (V : MorphismProperty J) [V.IsMultiplicative] (n : ℕ) :=
  diagrams ((Joyal.Nerves.localized V).op ⊗ localTargets n) Spaces

/-- The nerve of all comparison maps lands in the quasicategory
of functors out of the actual opposite of the localized source. -/
structure Diagram (E : J ⥤ PositiveDiagram n) (V : MorphismProperty J) [V.IsMultiplicative] where
  family : nerve (Tests n) ⟶ Functors V n
  agrees : ExtendsTests E (oppositeUnit (Joyal.Nerves.unit V))
    (Joyal.Nerves.unit (targetWeak n)) (Joyal.Nerves.unit Small.weak) family
  coherent : Chain.Coherent (K := Functors V n) (Chain.mapped family)

def ExactSource.diagram [V.IsMultiplicative] (u : ExactSource E V) : Diagram E V := by
  let _ := (Joyal.Nerves.test Small.weak).target
  have h := u.coherent (nerve_test (Joyal.Nerves.test V))
    (Joyal.Nerves.test (targetWeak n)) (Joyal.Nerves.test Small.weak).arrows
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.2⟩

theorem Diagram.restrict [V.IsMultiplicative] (r : Diagram E V) (s : Test F) :
    (oppositeUnit (Joyal.Nerves.unit V) ⊗ₘ Joyal.Nerves.unit (targetWeak n)) ≫
      entry r.family s = unlocalized E F := r.agrees.entry_at s

open scoped WeakUnits.Geometry.RecursiveEnrichment in
def realizedDiagram (n : ℕ) : Diagram (enriched n) (inputMarks n) :=
  (exact_enriched n).diagram

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
