module
public import Geometry.RelativeInterval

@[expose] public section

/-! # Invertible families admit interval homotopies fixed at their source -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open Joyal.Prism (atPoint endAt Good)
open SSet.HomotopyCategory (homMk)
namespace Inv

open SimplicialHo

theorem inverses (X : SSet.{u}) [X.Quasicategory] :
    Inverses (atEnd X 0) (constant X) :=
  trivial_inverses source _ (constant_end _ _)

theorem from_start [X.Quasicategory] (a : Y ⟶ obj X) :
    Related ((a ≫ atEnd X 0) ≫ constant X) a :=
  over_related source (by rw [Category.assoc,constant_end,Category.comp_id])

theorem related [X.Quasicategory] (f : Δ[1] ⊗ Y ⟶ X) (h : Good f) :
    Related (endAt Y 0 ≫ f) (endAt Y 1 ≫ f) := by
  have d := related_post (from_start (name f h)) (atEnd X 1)
  rw [Category.assoc,constant_end,Category.comp_id,atEnd_fac,atEnd_fac,path_name] at d
  exact d

theorem lift_family [X.Quasicategory] (i : Y ⟶ Z) [Mono i]
    (f : Δ[1] ⊗ Y ⟶ X) (g : Z ⟶ X) (e : endAt _ 0 ≫ f = i ≫ g) (h : Good f) :
    ∃ F : Δ[1] ⊗ Z ⟶ X, endAt _ 0 ≫ F = g ∧ Δ[1] ◁ i ≫ F = f ∧ Good F := by
  obtain ⟨b,u,v⟩ := transport i (name f h) g (by rw [atEnd_fac,path_name,e])
  exact ⟨path b, (atEnd_fac b _).symm.trans v, by rw [← path_pre,u,path_name],good b⟩

end Inv
end
end WeakUnits.Geometry.Joyal
