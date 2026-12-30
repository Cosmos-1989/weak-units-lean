module
public import Geometry.IntrinsicSlotRestriction

@[expose] public section

/-! # Products of chains for the event orders of the slot cells themselves -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
variable {B : Thin} {A : Allocation B} (U : Cutting.Assembly K a A)
abbrev Inside (b : Obj B) := ∀ i, OnOrder (Events K (U.cell b i))

abbrev Outside (b : Obj B) := Product (K := K) (a := a) U.slots b

def cells (b : Obj B) : IsoCat (Outside U b) (Inside U b) where
  functor := {
    obj := fun s i => relabel (positions U b i) (s i)
    map := fun h i => homOfLE ((relabel (positions U b i)).monotone (leOfHom (h i)))
    map_id := fun _ => by funext i; exact Subsingleton.elim _ _
    map_comp := fun _ _ => by funext i; exact Subsingleton.elim _ _ }
  inverse := {
    obj := fun s i => (relabel (positions U b i)).symm (s i)
    map := fun h i => homOfLE ((relabel (positions U b i)).symm.monotone (leOfHom (h i)))
    map_id := fun _ => by funext i; exact Subsingleton.elim _ _
    map_comp := fun _ _ => by funext i; exact Subsingleton.elim _ _ }
  unit_eq := CategoryTheory.Functor.ext
    (fun t => funext fun i => ((relabel (positions U b i)).symm_apply_apply (t i)).symm)
    fun _ _ _ => by funext i; exact Subsingleton.elim _ _
  counit_eq := CategoryTheory.Functor.ext
    (fun t => funext fun i => (relabel (positions U b i)).apply_symm_apply (t i))
    fun _ _ _ => by funext i; exact Subsingleton.elim _ _

abbrev externalDiagram := products (K := K) (a := a) U.slots

def internalDiagram : Obj B ⥤ Cat.{0,0} :=
  (externalDiagram U).copyObj (fun b => Cat.of (Inside U b)) (fun b => inCat (cells U b))

def coordinateIso : externalDiagram U ≅ internalDiagram U :=
  (externalDiagram U).isoCopyObj (fun b => Cat.of (Inside U b)) (fun b => inCat (cells U b))

theorem cell_map {b c : Obj B} (f : b ⟶ c) (s : Inside U b) (i : A.J c) :
    (((internalDiagram U).map f).toFunctor.obj s i).val =
      Set.Ioo ⊥ ⊤ ∩ pre (finer U f i) '' (s (A.parent (leOfHom f) i)).val := by
  have e := intrinsic_cuts U f i
    ((relabel (positions U b (A.parent (leOfHom f) i))).symm (s (A.parent (leOfHom f) i)))
  rw [OrderIso.apply_symm_apply] at e
  exact e

end
end WeakUnits.Geometry.Subdivision.SlotCuts
