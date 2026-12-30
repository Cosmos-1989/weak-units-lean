module
public import Geometry.EnrichedMarkedTests
public import Geometry.CanonicalMarkedNerve
public import Geometry.MarkedNerveTransformations

@[expose] public section

/-! # The two input quasicategories and the space-valued comparison -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

open Joyal.Marked (Inverts IsLocalization ExtensionTest boxes)
open Joyal.Nerves (mark)
open MonoidalCategory
open SimplicialHo (Related)
open scoped Simplicial
variable {J : Type 1} [Category.{0} J] {V : MorphismProperty J}
    {E : J ⥤ PositiveDiagram n} {F G : Pairs n ⥤ SSet.{0}}
    {A B T : SSet.{1}} {i : nerve Jᵒᵖ ⟶ A} {j : nerve (Targets n) ⟶ B}
    {l : nerve SSet.{0} ⟶ T}
scoped instance spaces_multiply : Small.weak.IsMultiplicative where
  id_mem K := (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv
    (Small.equivalence.mp (Small.iso (Iso.refl K))))
  comp_mem _ _ a b := (Small.weak_iff _).mpr
    (Pasting.KanTest.comp ((Small.weak_iff _).mp a) ((Small.weak_iff _).mp b))

scoped instance targets_multiply (n : ℕ) : (targetWeak n).IsMultiplicative where
  id_mem X := Cobase.fixed X.obj
  comp_mem _ _ a b := Cobase.transit a b

abbrev Spaces := Joyal.Nerves.localized Small.weak
abbrev localTargets (n : ℕ) := Joyal.Nerves.localized (targetWeak n)
abbrev parameters (V : MorphismProperty J) [V.IsMultiplicative] (n : ℕ) :=
  Joyal.Nerves.localized V.op ⊗ localTargets n

def raw (E : J ⥤ PositiveDiagram n) (F : Pairs n ⥤ SSet.{0}) :
    nerve Jᵒᵖ ⊗ nerve (Targets n) ⟶ nerve SSet.{0} :=
  Joyal.Nerves.evaluate (arguments E ⋙ F)

theorem local_parameters (V : MorphismProperty J) [V.IsMultiplicative] (n : ℕ) :
    ExtensionTest (boxes (mark V.op) (mark (targetWeak n)))
      (Joyal.Nerves.unit V.op ⊗ₘ Joyal.Nerves.unit (targetWeak n)) :=
  Joyal.Nerves.product _ _

theorem ExactSource.inverts_raw (u : ExactSource E V) (s : Test F)
    (d : Inverts (mark Small.weak) l) :
    Inverts (boxes (mark V.op) (mark (targetWeak n))) (raw E F ≫ l) :=
  Joyal.Nerves.evaluate_marked (F := arguments E ⋙ F)
    (fun ⦃_ _⦄ p g => (s.change _ (u.changes p g)).weak) d

theorem Test.compare_raw [T.Quasicategory] (E : J ⥤ PositiveDiagram n) (s : Test F)
    (d : Inverts (mark Small.weak) l) :
    Related (raw E (mappings n) ≫ l) (raw E F ≫ l) :=
  Joyal.Nerves.equivalent_product (Functor.whiskerLeft (arguments E) s.comparison)
    (fun x => (s.equiv ((arguments E).obj x)).weak) d

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
