module
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

@[expose] public section

/-! # Ordinary localization carries terminal objects to terminal objects -/

namespace WeakUnits.Geometry.Terminal
open CategoryTheory Limits
noncomputable section
universe u v w z
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

/-- A terminal object stays terminal for an arbitrary ordinary localization.
The cone over the identity descends by fullness of precomposition. -/
def localized (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    {T : C} (t : IsTerminal T) : IsTerminal (L.obj T) := by
  let K : D ⥤ D := (Functor.const D).obj (L.obj T)
  let e : L ⋙ 𝟭 D ⟶ L ⋙ K :=
    { app := fun X => L.map (t.from X)
      naturality := by
        intro X Y f
        change L.map f ≫ L.map (t.from Y) = L.map (t.from X) ≫ 𝟙 (L.obj T)
        rw [Category.comp_id,← L.map_comp,t.hom_ext (f ≫ t.from Y) (t.from X)] }
  let F := (Functor.whiskeringLeft C D D).obj L
  letI : F.Full := Localization.full_whiskeringLeft L W D
  let a : 𝟭 D ⟶ K := F.preimage e
  have b : a.app (L.obj T) = 𝟙 (L.obj T) := by
    have r : a.app (L.obj T) = L.map (t.from T) := congr_app (F.map_preimage e) T
    rw [r,t.hom_ext (t.from T) (𝟙 T),L.map_id]
  refine IsTerminal.ofUniqueHom (fun X => a.app X) (fun X f => ?_)
  have r : f ≫ a.app (L.obj T) = a.app X ≫ 𝟙 (L.obj T) := a.naturality f
  rw [b,Category.comp_id] at r
  exact r.trans (Category.comp_id _)

def localized_of_weak (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    {S T : C} (t : IsTerminal T) (f : S ⟶ T) (h : W f) : IsTerminal (L.obj S) :=
  (localized L W t).ofIso (Localization.isoOfHom L W f h).symm

end
end WeakUnits.Geometry.Terminal
