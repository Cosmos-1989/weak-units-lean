module
public import Geometry.SlotCutRestriction

@[expose] public section

/-! # The slot diagram of products of lower-set chains and its transition maps -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
variable {B : Thin} (S : Slots (K.E a) B)

abbrev Product (b : Obj B) := ∀ i, Chains K a (S.occ b i)

def levels (b : Obj B) : Obj (S.fibre (K.R a) b) ≃o Product S b where
  toFun t i := extract (t i)
  invFun s i := pack (s i)
  left_inv t := funext fun _ => pack_extract _
  right_inv s := funext fun _ => extract_pack _
  map_rel_iff' := by
    intro u v
    exact forall_congr' (fun i => extract_le (u i) (v i))

def fibreIso (b : Obj B) : IsoCat (Obj (S.fibre (K.R a) b)) (Product S b) where
  functor := {
    obj := levels S b
    map := fun h i => homOfLE ((levels S b).monotone (leOfHom h) i)
    map_id := fun _ => by funext i; exact Subsingleton.elim _ _
    map_comp := fun _ _ => by funext i; exact Subsingleton.elim _ _ }
  inverse := {
    obj := (levels S b).symm
    map := fun h => homOfLE ((levels S b).symm.monotone (fun i => leOfHom (h i))) }
  unit_eq := functor_ext fun t => ((levels S b).symm_apply_apply t).symm
  counit_eq := CategoryTheory.Functor.ext (fun t => (levels S b).apply_symm_apply t)
    fun _ _ _ => by funext i; exact Subsingleton.elim _ _

def products : Obj B ⥤ Cat.{0,0} :=
  (flagFamily S (K.R a)).copyObj (fun b => Cat.of (Product S b))
    (fun b => inCat (fibreIso S b))

def natural : flagFamily S (K.R a) ≅ products S :=
  (flagFamily S (K.R a)).isoCopyObj (fun b => Cat.of (Product S b))
    (fun b => inCat (fibreIso S b))

theorem map_slot {b c : Obj B} (f : b ⟶ c) (s : Product S b) (i : S.J c) :
    ((products S).map f).toFunctor.obj s i =
      restrict (S.incl (leOfHom f) i) (s (S.parent (leOfHom f) i)) := rfl

theorem transition {b c : Obj B} (f : b ⟶ c) (s : Product S b) (i : S.J c) :
    (((products S).map f).toFunctor.obj s i).val =
      Set.Ioo ⊥ ⊤ ∩ pull (S.incl (leOfHom f) i) '' (s (S.parent (leOfHom f) i)).val :=
  cuts _ _

end
end WeakUnits.Geometry.Subdivision.SlotCuts
