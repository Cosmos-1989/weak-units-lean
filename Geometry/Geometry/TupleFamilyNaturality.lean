module
public import Geometry.TupleFamilyIso

@[expose] public section

/-! # Compatibility with functoriality and transport of component bijections -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices point_name)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
theorem compatible (K : SSet.{1}) (f : X ⟶ Y) (e : images f x = y)
    (h : images ((ihom K).map f) (tuple K x) = tuple K y) :
    sendMaps ((ihom K).map f) _ _ h ≫ extract K y =
      extract K x ≫ (ihom K).map (sendMaps f x y e) := by
  apply read_injective
  rw [read_extract,evaluate_send,expand_post,read_post]
  have t := read_extract (K := K) (x := x) (𝟙 _)
  rw [Category.id_comp,MonoidalCategory.whiskerLeft_id,Category.id_comp] at t
  rw [t]

theorem components_iso {a : X ⟶ Y} (e : IsIso a) : Function.Bijective (SSet.mapπ₀ a) :=
  Large.IsHomotopyEquivalence.components
    ⟨inv a,by rw [IsIso.hom_inv_id]; exact .refl _,by rw [IsIso.inv_hom_id]; exact .refl _⟩

theorem components_transfer {A B C D : SSet.{1}} {p : A ⟶ B} {q : C ⟶ D}
    {i : A ⟶ C} {j : B ⟶ D} (r : p ≫ j = i ≫ q) (l : IsIso i)
    (s : IsIso j) (h : Function.Bijective (SSet.mapπ₀ p)) :
    Function.Bijective (SSet.mapπ₀ q) := by
  apply (Function.Bijective.of_comp_iff _ (components_iso l)).mp
  have e : SSet.mapπ₀ q ∘ SSet.mapπ₀ i = SSet.mapπ₀ j ∘ SSet.mapπ₀ p := by
    funext z
    obtain ⟨z,rfl⟩ := π₀.mk_surjective z
    exact congrArg (fun f : A ⟶ D => π₀.mk (X := D) (f.app _ z)) r.symm
  rw [e]
  exact (components_iso s).comp h

theorem detect_family {v : Vertices (diagrams K X) m} {w : Vertices (diagrams K Y) m}
    (f : X ⟶ Y) (e : images f x = y) (l : v = tuple K x) (r : w = tuple K y)
    (u : images ((ihom K).map f) v = w)
    (h : Function.Bijective (SSet.mapπ₀ (sendMaps _ _ _ u))) :
    Function.Bijective (SSet.mapπ₀ ((ihom K).map (sendMaps _ _ _ e))) := by
  subst v w
  exact components_transfer (compatible K f e u) (invertible K x) (invertible K y) h

end
end WeakUnits.Geometry.Rectangular.Parameters
