module
public import Geometry.TruncatedReflection
public import Geometry.PresheafProjection

@[expose] public section

/-! # Adjunction on components for the complete truncated reflection -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {n : ℕ} {A B D T : Full (theta n)}

namespace Reflection
open Theta.Positive

abbrev proj (n : ℕ) := project (theta n)

theorem pre_bijective (a : A ⟶ B) (k : Pasting.HEquiv ((readMap a).into (read T))) :
    Function.Bijective (fun f : (proj n).obj B ⟶ (proj n).obj T => (proj n).map a ≫ f) := by
  constructor
  · intro f g e
    obtain ⟨v,rfl⟩ := (proj n).map_surjective f
    obtain ⟨w,rfl⟩ := (proj n).map_surjective g
    exact (same (f := v) (g := w)).mpr (k.one
      ((same (f := a ≫ v) (g := a ≫ w)).mp e))
  intro f
  obtain ⟨v,rfl⟩ := (proj n).map_surjective f
  obtain ⟨s,e⟩ := k.onto (readMap v).plain
  rw [← Transform.plain_forget s] at e
  let w := maps B T (Transform.forget s)
  exact ⟨(proj n).map w,(same (f := a ≫ w) (g := v)).mpr e⟩

theorem unique_extension (A : Full (theta n)) (k : spaces n T) :
    Function.Bijective (fun f : (proj n).obj ((replacement n).obj A) ⟶ (proj n).obj T =>
      (proj n).map ((unit n).app A) ≫ f) :=
  pre_bijective _ (Models.unit_local _ _ ((model_iff _).mp k))

def objects (n : ℕ) : ObjectProperty (Ho (theta n)) := fun X => spaces n X.val

abbrev Local (n : ℕ) := (objects n).FullSubcategory
abbrev inclusion (n : ℕ) : Local n ⥤ Ho (theta n) := (objects n).ι

def asLocal (X : Ho (theta n)) : Local n :=
  ⟨(proj n).obj ((replacement n).obj X.val),replaced X.val⟩

def bijection (X : Ho (theta n)) (Y : Local n) :
    (asLocal X ⟶ Y) ≃ (X ⟶ (inclusion n).obj Y) :=
  (objects n).fullyFaithfulι.homEquiv.trans
    (Equiv.ofBijective _ (unique_extension X.val (T := Y.obj.val) Y.property))

theorem natural_right (X : Ho (theta n)) (Y Y' : Local n) (g : Y ⟶ Y') (h : asLocal X ⟶ Y) :
    bijection X Y' (h ≫ g) = bijection X Y h ≫ (inclusion n).map g :=
  (Category.assoc ((proj n).map ((unit n).app X.val)) h.hom g.hom).symm

def reflectHo (n : ℕ) : Ho (theta n) ⥤ Local n :=
  CategoryTheory.Adjunction.leftAdjointOfEquiv (G := inclusion n) bijection natural_right

def adjunction (n : ℕ) : reflectHo n ⊣ inclusion n :=
  CategoryTheory.Adjunction.adjunctionOfEquivLeft (G := inclusion n) bijection natural_right

def localEquivalences (n : ℕ) : MorphismProperty (Ho (theta n)) :=
  (MorphismProperty.isomorphisms _).inverseImage (reflectHo n)

instance (n : ℕ) : (reflectHo n).IsLocalization (localEquivalences n) :=
  (adjunction n).isLocalization

end Reflection
end
end WeakUnits.Geometry.Sites
