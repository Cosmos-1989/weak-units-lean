module
public import Geometry.QuasiMarkedArguments

@[expose] public section

/-! # Derived mapping spaces on arbitrary localized input categories -/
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
/-- Both slots are localized, and restrictions agree by a natural equivalence. -/
def Lifts (E : J ⥤ PositiveDiagram n) (F : Pairs n ⥤ SSet.{0})
    (i : nerve Jᵒᵖ ⟶ A) (j : nerve (Targets n) ⟶ B) (l : nerve SSet.{0} ⟶ T)
    (g : A ⊗ B ⟶ T) : Prop :=
  Related ((i ⊗ₘ j) ≫ g) (raw E F ≫ l)

variable [T.Quasicategory]

theorem ExactSource.factors [V.ContainsIdentities] (u : ExactSource E V)
    (s : Test F) (a : IsLocalization (mark V.op) i)
    (b : IsLocalization (mark (targetWeak n)) j) (d : Inverts (mark Small.weak) l) :
    ∃ g, Lifts E F i j l g :=
  a.factor_product b (Joyal.Nerves.reflexive _) (Joyal.Nerves.reflexive _) (u.inverts_raw s d)

theorem Lifts.unique (a : IsLocalization (mark V.op) i)
    (b : IsLocalization (mark (targetWeak n)) j) {p q : A ⊗ B ⟶ T}
    (r : Lifts E F i j l p) (s : Lifts E F i j l q) : Related p q :=
  a.unique_product b (SimplicialHo.Related.trans r (SimplicialHo.Related.symm s))

theorem Lifts.compare (s : Test F) (t : Test G)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) {p q : A ⊗ B ⟶ T}
    (r : Lifts E F i j l p) (k : Lifts E G i j l q) : Related p q := by
  have h := (s.compare_raw E d).symm.trans (t.compare_raw E d)
  exact a.unique_product b ((SimplicialHo.Related.trans r h).trans
    (SimplicialHo.Related.symm k))

theorem ExactSource.common [V.ContainsIdentities] (u : ExactSource E V)
    (a : IsLocalization (mark V.op) i) (b : IsLocalization (mark (targetWeak n)) j)
    (d : Inverts (mark Small.weak) l) :
    ∃ g : A ⊗ B ⟶ T, ∀ {F : Pairs n ⥤ SSet.{0}}, Test F → Lifts E F i j l g := by
  obtain ⟨g,h⟩ := u.factors (mappingTest n) a b d
  exact ⟨g,fun {_} s => SimplicialHo.Related.trans h (s.compare_raw E d)⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
