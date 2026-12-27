module
public import Geometry.SmallWeakMaps

@[expose] public section

/-! # Simplicial presheaves with the objectwise model structure on maps -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

theorem rebuild_arrow {K L : SSet.{0}} (a : K ⟶ L) : HEq (arrow (extract a)) a := by
  obtain ⟨X,rfl⟩ := Small.ranges K
  obtain ⟨Y,rfl⟩ := Small.ranges L
  exact heq_of_eq ((homEquiv X Y).apply_symm_apply a)

theorem rebuild (F : Full C) : simplicial (read F) = F :=
  Functor.hext (fun i => Small.representation (F.obj i)) fun _ _ f => rebuild_arrow (F.map f)

theorem ranges (F : Full C) : ∃ X : Pre C, simplicial X = F := ⟨_,rebuild F⟩

def maps (F G : Full C) : Transform (read F) (read G) ≃ (F ⟶ G) where
  toFun a := (recover F).inv ≫ transform a ≫ (recover G).hom
  invFun := readMap
  left_inv _ := Transform.ext fun _ _ _ => rfl
  right_inv _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem read_comp (a : F ⟶ G) (b : G ⟶ H) :
    readMap (a ≫ b) = (readMap a).thenMap (readMap b) := rfl

theorem read_injective : Function.Injective (readMap (F := F) (G := G)) :=
  (maps F G).symm.injective

theorem mono_iff (a : F ⟶ G) :
    Mono a ↔ ∀ x n, Function.Injective (@((readMap a).val x).app n) := by
  rw [NatTrans.mono_iff_mono_app]
  exact ⟨fun h x n => (mono_iff_injective _).mp
    ((NatTrans.mono_iff_mono_app _).mp (h (op x)) (op ⦋n⦌)),
    fun h i => (NatTrans.mono_iff_mono_app _).mpr fun k =>
      (mono_iff_injective _).mpr (h i.unop k.unop.len)⟩

def pointwise (C : Theta.Cat) : MorphismProperty (Full C) :=
  fun _ _ a => ∀ i, Small.weak (a.app i)

theorem pointwise_iff (a : F ⟶ G) :
    pointwise C a ↔ ∀ x, Pasting.WeakMap ((readMap a).val x) :=
  ⟨fun h x => (Small.weak_map _).mp (h (op x)),
    fun h i => (Small.weak_map _).mpr (h i.unop)⟩

theorem pointwise_test (a : F ⟶ G) : pointwise C a ↔ Extension.objectwise a :=
  forall_congr' fun _ => Small.weak_iff _

end Sites

end
end WeakUnits.Geometry
