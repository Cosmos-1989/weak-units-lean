module
public import Geometry.VerticalCategory

@[expose] public section

/-! # The projection detects precisely vertical homotopy equivalences -/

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

open Rezk.Kan (Invertible)

theorem isIso_iff (f : A ⟶ B) :
    IsIso (project.map f) ↔ Invertible (readMap f) := by
  constructor
  · intro h
    obtain ⟨g,e⟩ := project.map_surjective (inv (project.map f))
    exact ⟨readMap g,(identified (𝟙 A) (f ≫ g)).mp
      (by rw [project.map_id,project.map_comp,e,IsIso.hom_inv_id]),
      (identified (𝟙 B) (g ≫ f)).mp
      (by rw [project.map_id,project.map_comp,e,IsIso.inv_hom_id])⟩
  rintro ⟨g,l,r⟩
  let u : B ⟶ A := (counit B).inv ≫ induced g ≫ (counit A).hom
  have a := (identified (𝟙 A) (f ≫ u)).mpr l
  have b := (identified (𝟙 B) (u ≫ f)).mpr r
  rw [project.map_id,project.map_comp] at a b
  exact ⟨project.map u,a.symm,b.symm⟩

theorem isIso_write (f : Tamsamani.Hom X Y) :
    IsIso (project.map (induced f)) ↔ Invertible f := by
  rw [isIso_iff]
  constructor
  · rintro ⟨g,l,r⟩
    exact ⟨((unit Y).comp g).comp (retract X),
      (l.pre (unit X)).post (retract X),(r.pre (unit Y)).post (retract Y)⟩
  rintro ⟨g,l,r⟩
  exact ⟨readMap (induced g),(l.pre (retract X)).post (unit X),
    (r.pre (retract Y)).post (unit Y)⟩

theorem pre_detects (f : A ⟶ B) :
    IsIso (project.map f) ↔
      ∀ T : Diagram.{u}, Function.Bijective (mapπ₀ (pre f T)) := by
  have a (T : Diagram.{u}) (b : project.obj B ⟶ project.obj T) :
      mapπ₀ (pre f T) b = project.map f ≫ b := by
    obtain ⟨g,rfl⟩ := project.map_surjective b
    exact component_pre _ _
  constructor
  · intro h T
    let e := asIso (project.map f)
    exact ⟨fun x y w => (cancel_epi (project.map f)).mp
      ((a T x).symm.trans (w.trans (a T y))),fun t =>
        ⟨e.inv ≫ t,(a T _).trans (e.hom_inv_id_assoc _)⟩⟩
  intro h
  obtain ⟨g,k⟩ := (h A).surjective (𝟙 (project.obj A))
  change project.obj B ⟶ project.obj A at g
  have l : project.map f ≫ g = 𝟙 _ := (a A g).symm.trans k
  refine ⟨g,l,(h B).injective ?_⟩
  exact (a B (g ≫ project.map f)).trans (by
    rw [← Category.assoc,l,Category.id_comp]
    exact ((a B (𝟙 _)).trans (Category.comp_id _)).symm)

end
end WeakUnits.Geometry.Bisimplicial
