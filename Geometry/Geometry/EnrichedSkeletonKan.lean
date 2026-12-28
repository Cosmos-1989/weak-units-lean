module
public import Geometry.ChosenBoundary
public import Geometry.MappingYoneda

@[expose] public section

/-! # Enriched adjunction for every right extension along a small site functor -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}

def cut (i : Theta.Fun D C) (F G : Full C) :
    Mapping F G ⟶ Mapping (res i ⋙ F) (res i ⋙ G) :=
  arrow (X := (read F).maps (read G))
    (Y := ((read F).pull i).maps ((read G).pull i)) ⟨fun u => u.pull i,fun _ _ => rfl⟩

theorem cut_family (u : K ⟶ Mapping F G) :
    represent (res i ⋙ F) (res i ⋙ G) K (u ≫ cut i F G) =
      (res i).whiskerLeft (represent F G K u) := rfl

theorem cut_pre {A : Full C} (a : A ⟶ F) :
    pre a G ≫ cut i A G = cut i F G ≫ pre ((res i).whiskerLeft a) (res i ⋙ G) := rfl

theorem cut_post {A : Full C} (a : G ⟶ A) :
    post F a ≫ cut i F A = cut i F G ≫ post _ ((res i).whiskerLeft a) := rfl

variable (F : Full C) (c : res i ⋙ G ⟶ T)

def restrictMap : Mapping F G ⟶ Mapping (res i ⋙ F) T :=
  cut i F G ≫ post _ c

theorem formula (u : K ⟶ Mapping F G) :
    represent (res i ⋙ F) T K (u ≫ restrictMap F c) =
      (res i).whiskerLeft (represent F G K u) ≫ c := by
  rw [restrictMap,← Category.assoc,postcompose,cut_family]
  rfl

variable [G.IsRightKanExtension c]

def familyEquiv (K : SSet.{0}) :
    (K ⟶ Mapping F G) ≃ (K ⟶ Mapping (res i ⋙ F) T) :=
  (represent F G K).trans ((Functor.homEquivOfIsRightKanExtension G c (tensor F K)).trans
    (represent (res i ⋙ F) T K).symm)

theorem family_eq (u : K ⟶ Mapping F G) : u ≫ restrictMap F c = familyEquiv F c K u :=
  (represent _ _ _).injective ((formula F c u).trans
    ((represent (res i ⋙ F) T K).apply_symm_apply _).symm)

theorem invertible : IsIso (restrictMap F c) := by
  apply isIso_of_yoneda_map_bijective
  intro K
  change Function.Bijective (fun v : K ⟶ Mapping F G => v ≫ restrictMap F c)
  simp only [family_eq]
  exact (familyEquiv F c K).bijective

def enriched :
    Mapping F G ≅ Mapping (res i ⋙ F) T :=
  letI := invertible F c
  asIso (restrictMap F c)

end
end WeakUnits.Geometry.Sites.Skeleton
