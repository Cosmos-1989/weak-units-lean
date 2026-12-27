module
public import Geometry.HorizontalHorns

@[expose] public section

/-! # Every horizontal slice of a complete Segal space is a quasicategory -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Underlying
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)
open Large (encode decode)
open Rezk.Kan.CSS (row)
open MG.Inner (horn)
variable {i : Fin (n+1)} {K L : SSet.{1}} {A B : Diagram.{1}}

theorem transfer {K L : SSet.{1}} (e : K ≅ L) (q : K.Quasicategory) :
    L.Quasicategory := by
  constructor
  intro n i f h₀ hₙ
  obtain ⟨g,h⟩ := q.hornFilling' (f ≫ e.inv) h₀ hₙ
  exact ⟨g ≫ e.hom,by rw [← Category.assoc,← h,Category.assoc,e.inv_hom_id,Category.comp_id]⟩

theorem families (d : Complete A) (K : SSet.{1}) : (parameter A K).Quasicategory :=
  transfer (Functor.isoWhiskerRight (counit A) (coyoneda.obj (op K))) (parameter_quasi d K)

abbrev slice (A : Diagram.{1}) (k : ℕ) : SSet.{1} :=
  A ⋙ (CategoryTheory.evaluation _ _).obj (op ⦋k⦌)

def yoneda (A : Diagram.{1}) (k : ℕ) : parameter A Δ[k] ≅ slice A k :=
  NatIso.ofComponents (fun p => (SSet.yonedaEquiv (X := A.obj p) (n := ⦋k⦌)).toIso)
    (by intro p q f; apply ConcreteCategory.hom_ext; intro; rfl)

theorem slices (d : Complete A) (k : ℕ) : (slice A k).Quasicategory :=
  transfer (yoneda A k) (families d _)

theorem underlying (d : CSS.Complete X) : (Ho.horizontal X).Quasicategory :=
  slices ((complete_iff X).mpr d) 0

end Underlying
end
end WeakUnits.Geometry.Bisimplicial
