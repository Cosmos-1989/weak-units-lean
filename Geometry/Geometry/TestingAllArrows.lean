module
public import Geometry.LocalMappingComponents
public import Geometry.ChosenHomotopyCategory

@[expose] public section

/-! # Testing all arrows by maps of complete fibrant models -/
namespace WeakUnits.Geometry.Localization.StrictTest
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Joyal.Marked (IsLocalization)
open Joyal (IsoEdge)
variable {C D : Relative.{1,0}} {X Y Z : SSet.{1}}
theorem detect {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (U : A ⥤ B) [U.Full] [U.EssSurj] (G : B ⥤ E)
    (k : ∀ ⦃a b : A⦄ (f : a ⟶ b), IsIso (G.map (U.map f)) → IsIso (U.map f))
    {x y : B} (g : x ⟶ y) (h : IsIso (G.map g)) : IsIso g := by
  let e := U.objObjPreimageIso x
  let d := U.objObjPreimageIso y
  let t := e.hom ≫ g ≫ d.inv
  have w : IsIso (G.map t) := by
    rw [show t = e.hom ≫ g ≫ d.inv from rfl,G.map_comp,G.map_comp]
    infer_instance
  have r : IsIso t := by
    have l := k (U.preimage t) (by rw [U.map_preimage]; exact w)
    rwa [U.map_preimage] at l
  have q : e.inv ≫ t ≫ d.hom = g := by
    dsimp only [t]
    simp
  rw [← q]
  infer_instance

theorem full_models {I : Theta.Cat} (P : Sites.Presented I) :
    (includeWords (Sites.models P.models)).Full where
  map_surjective {x y} t := by
    obtain ⟨s,rfl⟩ := (P.modelWords x.val y.val).surjective t
    obtain ⟨f,rfl⟩ := Sites.component_surjective _ _ s
    let g : (Sites.models P.models).Hom x.val y.val := ObjectProperty.homMk f
    exact ⟨g,(P.modelWords_map g).symm⟩

theorem word_objects (D : Relative.{1,0}) : (includeWords D).EssSurj where
  mem_essImage x := ⟨⟨x.val⟩,⟨Iso.refl x⟩⟩

variable [(weak C).IsMultiplicative] {i : original C ⟶ X}

theorem transport (a : IsLocalization (marked C) i) (R : RelFun D C)
    (h : Ordinary.Equivalence R.induced) (v : (includeWords D).Full) :
    ((localizer R).functor ⋙ chosenHo i).Full ∧
      ((localizer R).functor ⋙ chosenHo i).EssSurj := by
  have w := word_objects D
  have k := chosen_equivalence a
  have m := Categories.equivalence h
  rw [← chosen_factor a,← CategoryTheory.Functor.assoc,Categories.square]
  exact ⟨inferInstance,inferInstance⟩

end
end WeakUnits.Geometry.Localization.StrictTest
