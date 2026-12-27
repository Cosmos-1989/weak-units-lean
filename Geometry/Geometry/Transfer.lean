module
public import Geometry.Adjunction

@[expose] public section

/-! # The mapping-space test implies an actual homotopy equivalence on realizations -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open MonoidalCategory Pasting
variable {X Y Z : Pasting.Simp} {A B : TopCat.{0}}

open Theta.DiscreteTarget (bare point)
variable {f : Pasting.Map X Y}

theorem lift_singular (h : KanTest f) (s : Pasting.Map X (singular B)) :
    ∃ t : Pasting.Map Y (singular B), Homotopic (f.thenMap t) s := by
  obtain ⟨t,e⟩ := (h (K := singular B) (singular_kan B)).onto (point s)
  exact ⟨bare t,Functions.pathMap e⟩

theorem cancel_singular (h : KanTest f) {u v : Pasting.Map Y (singular B)}
    (e : Homotopic (f.thenMap u) (f.thenMap v)) : Homotopic u v :=
  Functions.pathMap ((h (K := singular B) (singular_kan B)).one (x := point u)
    (y := point v) (Functions.mapPath e))

def universal (X : Pasting.Simp) := (adj X (space X)).symm (𝟙 _)

@[simp] theorem universal_eq (X : Pasting.Simp) :
    adj X (space X) (universal X) = 𝟙 _ := (adj _ _).apply_symm_apply _

theorem universal_natural (f : Pasting.Map X Y) :
    (universal X).thenMap (extract (TopCat.toSSet.map (realize f))) =
      f.thenMap (universal Y) := by
  apply (adj _ _).injective
  rw [adj_post,adj_pre,universal_eq,universal_eq,Category.id_comp,Category.comp_id]

theorem top_inverse (h : KanTest f) :
    ∃ g : space Y ⟶ space X,
      ContinuousMap.Homotopic (realize f ≫ g).hom (ContinuousMap.id (space X)) ∧
      ContinuousMap.Homotopic (g ≫ realize f).hom (ContinuousMap.id (space Y)) := by
  obtain ⟨s,l⟩ := lift_singular h (universal X)
  have t := l.post (extract (TopCat.toSSet.map (realize f)))
  rw [universal_natural] at t
  have r : Homotopic (s.thenMap (extract (TopCat.toSSet.map (realize f)))) (universal Y) :=
    cancel_singular h t
  have left := adj_homotopic l
  have right := adj_homotopic r
  rw [adj_pre,universal_eq] at left
  rw [adj_post,universal_eq] at right
  exact ⟨adj _ _ s,left,right⟩

/-- The forward map is the realization of the specified simplicial map.
No fibrancy or finiteness assumptions are imposed on its endpoints. -/
def equivalence (h : KanTest f) : ContinuousMap.HomotopyEquiv (space X) (space Y) :=
  ⟨(realize f).hom,(top_inverse h).choose.hom,
    (top_inverse h).choose_spec.1,(top_inverse h).choose_spec.2⟩

@[simp] theorem forward (h : KanTest f) :
    (equivalence h).toFun = (realize f).hom := rfl

def replacement (X : Pasting.Simp) :
    ContinuousMap.HomotopyEquiv (space X) (space (Shape.obj X)) := equivalence (Shape.tested X)

def before_replacement (h : HEquiv (Shape.map f)) :
    ContinuousMap.HomotopyEquiv (space X) (space Y) :=
  equivalence ((Shape.criterion f).mp h)

end
end WeakUnits.Geometry
