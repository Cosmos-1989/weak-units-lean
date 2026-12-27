module
public import Geometry.DiagramsOfModels

@[expose] public section

/-! # Taking components of the mapping simplicial sets of presheaves -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site SSet
variable {I : Theta.Cat} {A B C D : Full I}

theorem component_surjective (A B : Full I) :
    Function.Surjective (component (F := A) (G := B)) := by
  intro x
  obtain ⟨t,rfl⟩ := π₀.mk_surjective x
  obtain ⟨f,rfl⟩ := (vertices A B).surjective t
  exact ⟨f,rfl⟩

theorem component_pre (f : A ⟶ B) (g : B ⟶ C) :
    mapπ₀ (pre f C) (component g) = component (f ≫ g) := rfl

theorem component_post (f : A ⟶ B) (g : B ⟶ C) :
    mapπ₀ (post A g) (component f) = component (f ≫ g) := rfl

/-- Composition by precomposition. Naturality in the second argument
shows that the value is independent of the vertex in the first. -/
def compose (a : π₀ (Mapping A B)) (b : π₀ (Mapping B C)) : π₀ (Mapping A C) :=
  π₀.lift (fun x => mapπ₀ (pre ((vertices A B).symm x) C) b) (by
    intro x y e
    obtain ⟨g,rfl⟩ := component_surjective B C b
    rw [component_pre,component_pre,← component_post,← component_post]
    apply congrArg (mapπ₀ (post A g))
    have h (x : (Mapping A B) _⦋0⦌) : component ((vertices A B).symm x) = π₀.mk x :=
      congrArg (π₀.mk (X := Mapping A B)) ((vertices A B).apply_symm_apply x)
    rw [h,h]
    exact π₀.sound e) a

theorem compose_components (f : A ⟶ B) (g : B ⟶ C) :
    compose (component f) (component g) = component (f ≫ g) := rfl

structure Ho (I : Theta.Cat) where
  val : Full I

instance : Category (Ho I) where
  Hom A B := π₀ (Mapping A.val B.val)
  id A := component (𝟙 A.val)
  comp := compose
  id_comp {A B} t := by
    obtain ⟨f,rfl⟩ := component_surjective A.val B.val t
    exact congrArg component (Category.id_comp f)
  comp_id {A B} t := by
    obtain ⟨f,rfl⟩ := component_surjective A.val B.val t
    exact congrArg component (Category.comp_id f)
  assoc {A B C D} t s r := by
    obtain ⟨f,rfl⟩ := component_surjective A.val B.val t
    obtain ⟨g,rfl⟩ := component_surjective B.val C.val s
    obtain ⟨h,rfl⟩ := component_surjective C.val D.val r
    exact congrArg component (Category.assoc f g h)

def project (I : Theta.Cat) : Full I ⥤ Ho I where
  obj X := ⟨X⟩
  map := component
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (project I).Full where
  map_surjective {A B} := component_surjective A B

theorem project_iso (f : A ⟶ B) : IsIso ((project I).map f) ↔ ∃ g, Inverse f g := by
  constructor
  · intro h
    obtain ⟨g,e⟩ := (project I).map_surjective (X := B) (Y := A) (inv ((project I).map f))
    refine ⟨g,?_,?_⟩
    · change (project I).map f ≫ (project I).map g = 𝟙 _
      rw [e,IsIso.hom_inv_id]
    change (project I).map g ≫ (project I).map f = 𝟙 _
    rw [e,IsIso.inv_hom_id]
  rintro ⟨g,h,k⟩
  exact ⟨(project I).map g,h,k⟩

theorem invertible (f : A ⟶ B) (h : Fibrant A) (k : Fibrant B) :
    pointwise I f ↔ IsIso ((project I).map f) :=
  (pointwise_iff_inverse h k f).trans (project_iso f).symm

end
end WeakUnits.Geometry.Sites
