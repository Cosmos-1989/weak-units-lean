module
public import Geometry.InvertibleEdges

@[expose] public section

/-! # Source evaluation on invertible edges lifts against every monomorphism -/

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

def stay (X : SSet.{u}) : Δ[1] ⊗ X ⟶ X where
  app _ := ↾fun z => z.2
  naturality _ _ _ := rfl

theorem good_stay (X : SSet.{u}) : Good (stay X) := by
  intro x
  apply (isIso_iff (Edge.id x)).mp
  rw [HomotopyCategory.homMk_id]
  infer_instance

def constant (X : SSet.{u}) : X ⟶ obj X := name (stay X) (good_stay X)

theorem constant_end (X : SSet.{u}) (i : Fin 2) :
    constant X ≫ atEnd X i = 𝟙 _ := by
  rw [atEnd_fac,constant,path_name]
  rfl

theorem positive [X.Quasicategory] (n : ℕ) :
    HasLiftingProperty ∂Δ[n+1].ι (atEnd X 0) := by
  constructor
  intro f g sq
  have e : endAt _ 0 ≫ path f = ∂Δ[n+1].ι ≫ g := (atEnd_fac f _).symm.trans sq.w
  obtain ⟨F,l,r,h⟩ := Prism.extend _ _ e (good f)
  refine ⟨⟨name F h,?_,?_⟩⟩
  · apply path_injective
    rw [path_pre,path_name,r]
  rw [atEnd_fac,path_name,l]

theorem source_boundaries [X.Quasicategory] :
    SSet.modelCategoryQuillen.I.rlp (atEnd X 0) := by
  rintro _ _ _ ⟨n⟩
  cases n with
  | zero =>
    rw [boundary_zero]
    constructor
    intro f g w
    exact ⟨⟨g ≫ constant _,Subsingleton.elim _ _,by
      rw [Category.assoc,constant_end,Category.comp_id]⟩⟩
  | succ n => exact positive _

theorem source [X.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (atEnd X 0) := by
  rw [SSet.rlp_monomorphisms]
  exact source_boundaries

theorem transport [X.Quasicategory] (i : Y ⟶ Z) [Mono i] (a : Y ⟶ obj X)
    (g : Z ⟶ X) (e : a ≫ atEnd X 0 = i ≫ g) :
    ∃ b : Z ⟶ obj X, i ≫ b = a ∧ b ≫ atEnd X 0 = g := by
  let _ := source (X := X) i (show Mono i from inferInstance)
  have s : CommSq a i (atEnd X 0) g := ⟨e⟩
  exact ⟨s.lift,s.fac_left,s.fac_right⟩

end Inv
end
end WeakUnits.Geometry.Joyal
