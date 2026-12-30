module
public import Geometry.QuasiMarkedFactorization

@[expose] public section

/-! # Strict restrictions and equivalence of the descended space-valued bifunctors -/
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
open Joyal.Nerves (unit localized)
variable [V.IsMultiplicative]
def unlocalized (E : J ⥤ PositiveDiagram n) (F : Pairs n ⥤ SSet.{0}) :=
  raw E F ≫ Joyal.Nerves.unit Small.weak

abbrev both (V : MorphismProperty J) [V.IsMultiplicative] (n : ℕ) :=
  Joyal.Nerves.unit V.op ⊗ₘ Joyal.Nerves.unit (targetWeak n)

namespace ExactSource
variable (u : ExactSource E V)
include u

theorem strict_lift (s : Test F) :
    ∃ g : parameters V n ⟶ Spaces, both V n ≫ g = unlocalized E F := by
  let _ := (Joyal.Nerves.test Small.weak).target
  exact (local_parameters V n).extend _ (u.inverts_raw s (Joyal.Nerves.test Small.weak).arrows)

def spaces (s : Test F) : parameters V n ⟶ Spaces := (u.strict_lift s).choose

theorem restriction (s : Test F) : both V n ≫ u.spaces s = unlocalized E F :=
  (u.strict_lift s).choose_spec

theorem natural_equivalence (s : Test F) (t : Test G) : Related (u.spaces s) (u.spaces t) := by
  let _ := (Joyal.Nerves.test Small.weak).target
  apply (local_parameters V n).localization.uniqueness
  change Related (both V n ≫ _) (both V n ≫ _)
  rw [u.restriction,u.restriction]
  have d := (Joyal.Nerves.test Small.weak).arrows
  exact (s.compare_raw E d).symm.trans (t.compare_raw E d)

theorem coherent_family (s : Test F) (t : Test G) {K : SSet.{1}}
    (k : K ⟶ parameters V n) : Related (k ≫ u.spaces s) (k ≫ u.spaces t) :=
  Joyal.related_pre (u.natural_equivalence s t) k

end ExactSource

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
