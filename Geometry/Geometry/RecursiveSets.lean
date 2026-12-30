module
public import Geometry.RecursiveFamilyMaps
public import Geometry.GridModels

@[expose] public section

/-! # The base of the recursive relative category consists of sets and bijections -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace RecursiveModel
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Spine

def setWeak : MorphismProperty Type := fun _ _ f => Function.Bijective f

def sets : Relative.{1,0} where
  toCategory := Categories.read Type
  weak f := setWeak f

def embedSets : RelFun sets (rowModels 0) where
  obj := discreteSets.obj
  map f := discreteSets.map f
  one X := discreteSets.map_id X
  mul f g := discreteSets.map_comp f g
  weak f w := (bijections (discreteSets.map f)).mpr w

theorem sets_iso : RelativeIso embedSets where
  injective := fun _ _ h => congrArg underlying.obj h
  surjective := fun A => ⟨underlying.obj A,discrete_underlying A⟩
  faithful {X Y} := fun _ _ h => congrArg (underlying.map (X := discreteSets.obj X) (Y := discreteSets.obj Y)) h
  full := by
    intro X Y f
    exact ⟨underlying.map f,underlying.map_injective rfl⟩
  reflects := fun f w => (bijections (discreteSets.map f)).mp w

def objects (n : ℕ) : ObjectProperty (Nested n) :=
  fun U => DiscreteZero U ∧ Segal U

abbrev Stage (n : ℕ) := (objects n).FullSubcategory

def encode (n : ℕ) : Stage n ⥤ Models (n+1) :=
  (admissible (n+1)).lift ((objects n).ι ⋙ assemble n)
    (fun X => (good_iff X.obj).mp ((recursive_criterion X.obj).mpr X.property))

instance (n : ℕ) : (encode n).IsIso where
  bijective_obj := by
    refine ⟨fun _ _ h => ObjectProperty.FullSubcategory.ext
      (assemble_inj (congrArg (fun a : Models (n+1) => a.obj) h)),?_⟩
    intro A
    have h : GoodRows n (decompose A) := (good_iff _).mpr (by rw [recover]; exact A.property)
    exact ⟨⟨decompose A,(recursive_criterion _).mp h⟩,ObjectProperty.FullSubcategory.ext (recover A)⟩
  full := by unfold encode; infer_instance
  faithful := by unfold encode; infer_instance

end RecursiveModel
end
end WeakUnits.Geometry.Multi.Iteration
