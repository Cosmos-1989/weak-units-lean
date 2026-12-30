module
public import Geometry.ModelSpineLimit

@[expose] public section

/-! # Independence of the chosen iterated pullback -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace Spine
variable {P : Rows n} (h : Inner A) (L : Strings (series A) m)

theorem iso_weak {X Y : Models n} (e : X ≅ Y) : maps n e.hom.hom := by
  apply Essential.of_iso (f := expandMap e.hom.hom)
  intro p k
  let a := (admissible n).ι.mapIso e
  exact (isIso_iff_bijective (a.hom.app (op p))).mp (by infer_instance)

theorem composition {X Y Z : Models n} (f : X ⟶ Y) (g : Y ⟶ Z)
    (u : maps n f.hom) (v : maps n g.hom) : maps n (f ≫ g).hom :=
  Essential.comp (f := expandMap f.hom) (g := expandMap g.hom) u v

theorem transport {U : Nested n} {S T : Strings U m}
    (a : IsLimit S) (b : IsLimit T) (c : Strings U m) :
    maps n (a.lift c).hom → maps n (b.lift c).hom := by
  intro w
  rw [← IsLimit.lift_comp_conePointUniqueUpToIso_hom a b]
  exact composition _ _ w (iso_weak _)

/-- The definition refers only to the previous category, its weak
equivalences and the vertex and edge operators of the simplicial object. -/
def Segal (U : Nested n) : Prop :=
  ∀ m : ℕ, ∃ S : Strings U m, ∃ a : IsLimit S, maps n (a.lift (cone U m)).hom

theorem all_limits {U : Nested n} (s : Segal U) {S : Strings U m} (a : IsLimit S) :
    maps n (a.lift (cone U m)).hom := by
  obtain ⟨_,b,v⟩ := s m
  exact transport b a _ v

theorem segal_iff (h : Inner A) : Segal (nested h) ↔ ∀ m, maps n (h.comparison m) := by
  constructor
  · intro s m
    rw [← model_canonical]
    exact all_limits s _
  intro s m
  exact ⟨_,modelLimit h m,by rw [model_canonical]; exact s m⟩

end Spine
end
end WeakUnits.Geometry.Multi.Iteration
