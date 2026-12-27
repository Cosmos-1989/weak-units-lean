module
public import Geometry.TruncatedAdjunction

@[expose] public section

/-! # Ordinary localization of the full presheaf category at the truncated mapping tests -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {n : ℕ} {A B D T : Full (theta n)}

namespace Reflection
open Theta.Positive

abbrev realize (n : ℕ) : Full (theta n) ⥤ Local n := proj n ⋙ reflectHo n

theorem reflect_map (a : A ⟶ B) :
    (inclusion n).map ((realize n).map a) = (proj n).map ((replacement n).map a) := by
  apply (unique_extension A (replaced B)).injective
  let X := (proj n).obj A
  let Y := (proj n).obj B
  let b := bijection X (asLocal Y)
  have eq := b.apply_symm_apply ((proj n).map a ≫ bijection Y (asLocal Y) (𝟙 _))
  refine eq.trans ?_
  change (proj n).map a ≫ (proj n).map ((unit n).app B) ≫ 𝟙 _ =
    (proj n).map ((unit n).app A) ≫ (proj n).map ((replacement n).map a)
  rw [Category.comp_id]
  exact ((proj n).map_comp _ _).symm.trans
    ((congrArg (proj n).map ((unit n).naturality a)).trans ((proj n).map_comp _ _))

theorem test_iff (a : A ⟶ B) : tested n a ↔ IsIso ((realize n).map a) := by
  have h : tested n a ↔ IsIso ((inclusion n).map ((realize n).map a)) := by
    rw [reflect_map]
    exact (detect a).trans (invertible _ (replaced A).1.1 (replaced B).1.1)
  exact h.trans ⟨fun k => isIso_of_reflects_iso _ (inclusion n),fun k => (inclusion n).map_isIso _⟩

theorem contains_vertical (n : ℕ) : Vertical.equivalences (theta n) ≤ tested n :=
  fun _ _ f e => (test_iff f).mpr
    (let _ : IsIso ((proj n).map f) := Vertical.projects _ f e
     (reflectHo n).map_isIso _)

theorem contains_local (n : ℕ) : localEquivalences n ≤ (tested n).map (proj n) := by
  rintro ⟨R⟩ ⟨S⟩ g d
  obtain ⟨f,rfl⟩ := (proj n).map_surjective (X := R) (Y := S) g
  exact (tested n).map_mem_map (proj n) f ((test_iff f).mpr d)

instance (n : ℕ) : (realize n).IsLocalization (tested n) :=
  Functor.IsLocalization.comp (proj n) (reflectHo n) (Vertical.equivalences (theta n))
    (localEquivalences n) (tested n) (fun _ _ f e => (test_iff f).mp e)
    (contains_vertical n) (contains_local n)

def standard (n : ℕ) : (tested n).Localization ≌ Local n :=
  CategoryTheory.Localization.equivalenceFromModel (realize n) (tested n)

end Reflection
end
end WeakUnits.Geometry.Sites
