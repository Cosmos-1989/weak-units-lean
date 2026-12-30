module
public import Geometry.CartesianTower
public import WeakUnits.StrictGenerationLaws

@[expose] public section

/-! # Isomorphism between the two categories of generator-preserving maps -/
namespace WeakUnits.Geometry.Subdivision.Generators
open CategoryTheory StrictTower
open StrictTower.Globes.Internal.Computad
open StrictTower.Computad (Three)
open Rewriting.Computad (Map₃)
noncomputable section
variable {P Q : Globes.Internal.Computad}
/-- The same objects with two descriptions of morphisms. -/
structure Free where
  data : Globes.Internal.Computad

structure Partitioned where
  data : Globes.Internal.Computad

instance : Category.{0} Free where
  Hom X Y := Maps X.data Y.data
  id X := ⟨_,Preserves.identity X.data⟩
  comp f g := ⟨_,Preserves.comp f.property g.property⟩
  id_comp f := Subtype.ext (Three.left f.val)
  comp_id f := Subtype.ext (Three.right f.val)
  assoc f g h := Subtype.ext (Three.assoc f.val g.val h.val)

instance : Category.{0} Partitioned where
  Hom X Y := Substitutions X.data Y.data
  id X := Map₃.ident X.data.partitions.model
  comp f g := f.seq g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def realize : Partitioned ⥤ Free where
  obj X := ⟨X.data⟩
  map {X Y} f := realizeMap (P := X.data) (Q := Y.data) f
  map_id X := Subtype.ext (realize_id X.data)
  map_comp {X Y Z} f g := Subtype.ext (realize_comp (P := X.data) (Q := Y.data) (R := Z.data) f g)

instance : realize.IsIso where
  faithful := ⟨fun {X Y} => realize_faithful (P := X.data) (Q := Y.data)⟩
  full := ⟨fun {X Y} => realize_full (P := X.data) (Q := Y.data)⟩
  bijective_obj := ⟨fun _ _ h => congrArg (fun p => Partitioned.mk p.data) h,
    fun y => ⟨⟨y.data⟩,rfl⟩⟩

def comparison : IsoCat Partitioned Free := realize.asIsomorphism

def forget : Free ⥤ Unital.StrictCat 3 where
  obj X := ⟨X.data.T⟩
  map f := f.val

end
end WeakUnits.Geometry.Subdivision.Generators
