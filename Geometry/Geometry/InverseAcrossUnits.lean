module
public import Geometry.PresentedAdjunction
public import Geometry.PresheafPaths

@[expose] public section

/-! # Recognizing an equivalence by one arrow across a comparison square -/
namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory
noncomputable section
universe u v w z
variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
variable {A B U V : C}

/-- A diagonal in the square, with the two triangles commuting, witnesses
invertibility after any functor which inverts the two vertical sides. -/
theorem diagonal_iso (F : C ⥤ D) (f : A ⟶ B) (u : A ⟶ U) (v : B ⟶ V)
    (k : U ⟶ V) (d : B ⟶ U) (hu : IsIso (F.map u)) (hv : IsIso (F.map v))
    (sq : f ≫ v = u ≫ k) (l : f ≫ d = u) (r : d ≫ k = v) :
    IsIso (F.map f) := by
  have s : F.map f ≫ F.map v = F.map u ≫ F.map k := by
    rw [← F.map_comp,sq,F.map_comp]
  refine ⟨F.map d ≫ inv (F.map u),?_,?_⟩
  · rw [← Category.assoc,← F.map_comp,l,IsIso.hom_inv_id]
  apply (cancel_mono (F.map v)).1
  rw [Category.assoc,Category.assoc,s,IsIso.inv_hom_id_assoc,
    ← F.map_comp,r,Category.id_comp]

end
end WeakUnits.Geometry.Sites.Presented
