module
public import Geometry.AllMappingTests

@[expose] public section

/-! # The direct rectangular comparison is the long edge of a four-simplex -/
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
open SimplicialHo (diagrams)
open CategoryTheory.ComposableArrows (mk₀ mk₁ mk₄)
open MonoidalClosed
namespace Chain
variable (n : ℕ)

def project : (mappingTest n).name ⟶ (validTest n).name := ObjectProperty.homMk (projection n)
def derive : (validTest n).name ⟶ (positiveTest n).name :=
  ObjectProperty.homMk (strictToDerived n)
def pure : (positiveTest n).name ⟶ (pureTest n).name := ObjectProperty.homMk (toPure n)
def rows : (pureTest n).name ⟶ (gridTest n).name := ObjectProperty.homMk (toRectangles n)
def direct : (mappingTest n).name ⟶ (gridTest n).name :=
  ObjectProperty.homMk (projection n ≫ directly n)

def simplex : (nerve (Tests n)) _⦋4⦌ := mk₄ (project n) (derive n) (pure n) (rows n)

theorem commutes : project n ≫ derive n ≫ pure n ≫ rows n = direct n := by
  apply ObjectProperty.hom_ext
  change projection n ≫ strictToDerived n ≫ toPure n ≫ toRectangles n = projection n ≫ directly n
  rw [triangle]

theorem long_edge : (simplex n).hom = direct n := commutes n

end Chain

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
