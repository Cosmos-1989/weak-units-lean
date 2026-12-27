module
public import Geometry.MappingComponents

@[expose] public section

/-! # The homotopy category obtained by taking components of mapping simplicial sets -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

open SSet
variable {A B C D : Diagram.{u}}

/-- Composition by precomposition. Naturality in the second argument
shows that the value is independent of the vertex in the first. -/
def compose (a : π₀ (Mapping A B)) (b : π₀ (Mapping B C)) : π₀ (Mapping A C) :=
  π₀.lift (fun x => mapπ₀ (pre (element x) C) b) (by
    intro x y e
    obtain ⟨g,rfl⟩ := component_surjective B C b
    rw [component_pre,component_pre,← component_post,← component_post]
    apply congrArg (mapπ₀ (post A g))
    have h (x : (Mapping A B) _⦋0⦌) : component (element x) = π₀.mk x :=
      congrArg (π₀.mk (X := Mapping A B)) ((elements A B).apply_symm_apply x)
    rw [h,h]
    exact π₀.sound e) a

theorem compose_components (f : A ⟶ B) (g : B ⟶ C) :
    compose (component f) (component g) = component (f ≫ g) := rfl

structure Ho where
  val : Diagram.{u}

instance : Category (Ho.{u}) where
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

def project : Diagram.{u} ⥤ Ho.{u} where
  obj X := ⟨X⟩
  map := component
  map_id _ := rfl
  map_comp _ _ := rfl

instance : project.{u}.Full where
  map_surjective {A B} := component_surjective A B

theorem identified (f g : A ⟶ B) :
    project.map f = project.map g ↔ Rezk.Kan.Homotopic (readMap f) (readMap g) :=
  component_iff

theorem identified_write {f g : Tamsamani.Hom X Y} :
    project.map (induced f) = project.map (induced g) ↔ Rezk.Kan.Homotopic f g :=
  (identified _ _).trans
    ⟨fun h => (h.pre (unit X)).post (retract Y),fun h => (h.pre (retract X)).post (unit Y)⟩

end
end WeakUnits.Geometry.Bisimplicial
