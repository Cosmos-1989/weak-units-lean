module
public import Geometry.IteratedStageIsomorphism
public import Geometry.RecursiveRelativeCategory

@[expose] public section

/-! # Data of one stage in the recursive category, beginning with sets and bijections -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
def rowWeak (n : ℕ) : MorphismProperty (Models n) := fun _ _ f => maps n f.hom

/-- Each level carries a category, its weak arrows and its discrete objects.
The functor records the comparison to arrays of sets. -/
structure Level (n : ℕ) where
  Obj : Type 1
  [cat : Category.{0} Obj]
  weak : MorphismProperty Obj
  discrete : ObjectProperty Obj
  view : Obj ⥤ Models n
  [iso : view.IsIso]
  marks : Detects view weak (rowWeak n)
  points : ∀ x, discrete x ↔ Constant (view.obj x).obj

attribute [instance] Level.cat Level.iso

def initial : Level 0 where
  Obj := Type
  weak := RecursiveModel.setWeak
  discrete := fun _ => True
  view := discreteSets
  iso := {
    bijective_obj := ⟨fun _ _ h => congrArg underlying.obj h,
      fun Y => ⟨_,discrete_underlying Y⟩⟩
    faithful := ⟨fun {_ _ _ _} h => congrArg (underlying.map (X := discreteSets.obj _)
      (Y := discreteSets.obj _)) h⟩
    full := by
      constructor
      intro X Y f
      exact ⟨underlying.map f, underlying.map_injective rfl⟩ }
  marks f := bijections (discreteSets.map f)
  points x := ⟨fun _ => ⟨x,⟨Iso.refl _⟩⟩,fun _ => trivial⟩

namespace Level
variable (L : Level n)

def condition : ObjectProperty (SimplicialObject L.Obj) :=
  fun U => L.discrete (U.obj (op ⦋0⦌)) ∧ Segal L.weak U

abbrev Stage := L.condition.FullSubcategory

theorem condition_iff (U : SimplicialObject L.Obj) :
    L.condition U ↔ RecursiveModel.objects n ((post L.view).obj U) :=
  and_congr (L.points _) (segal_iff L.marks U)

def flattenStage : L.Stage ⥤ RecursiveModel.Stage n :=
  onFull L.condition (RecursiveModel.objects n) (post L.view) L.condition_iff

instance : L.flattenStage.IsIso := by
  let _ := post_iso L.view
  exact onFull_iso _ _ _ _

end Level

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
