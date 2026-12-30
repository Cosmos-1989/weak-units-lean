module
public import Geometry.MarkedFamilyDescent
public import Geometry.SpaceValuedBifunctors

@[expose] public section

/-! # A single simplicial family for all marked comparison maps -/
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
def tested (n : ℕ) : ObjectProperty (Pairs n ⥤ SSet.{0}) := fun R => Nonempty (Test R)
abbrev Tests (n : ℕ) := (tested n).FullSubcategory
def Test.name (s : Test F) : Tests n := ⟨F,⟨s⟩⟩

def allTests (E : J ⥤ PositiveDiagram n) :
    Tests n ⥤ Jᵒᵖ × Targets n ⥤ SSet.{0} :=
  (tested n).ι ⋙ (Functor.whiskeringLeft _ _ _).obj (arguments E)

def indexed (E : J ⥤ PositiveDiagram n) (l : nerve SSet.{0} ⟶ T) :=
  Joyal.Nerves.family (allTests E) l

theorem indexed_at (E : J ⥤ PositiveDiagram n) (l : nerve SSet.{0} ⟶ T) (s : Test F) :
    (indexed E l).app (op ⦋0⦌) (mk₀ s.name) = Joyal.vertices _ _ (raw E F ≫ l) :=
  Joyal.Nerves.family_vertex (allTests E) l s.name

def ExtendsTests (E : J ⥤ PositiveDiagram n) (i : nerve Jᵒᵖ ⟶ A)
    (j : nerve (Targets n) ⟶ B) (l : nerve SSet.{0} ⟶ T)
    (r : nerve (Tests n) ⟶ diagrams (A ⊗ B) T) :=
  r ≫ (MonoidalClosed.pre (i ⊗ₘ j)).app T = indexed E l

theorem ExactSource.extends_tests [V.ContainsIdentities] [T.Quasicategory]
    (u : ExactSource E V) (a : ExtensionTest (mark V.op) i)
    (b : ExtensionTest (mark (targetWeak n)) j) (d : Inverts (mark Small.weak) l) :
    ∃ r, ExtendsTests E i j l r := by
  refine Joyal.Nerves.family_restrict (allTests E) a b l ?_
  rintro ⟨H,⟨s⟩⟩
  exact u.inverts_raw s d

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
