module
public import Geometry.RealizeCylinder
public import Geometry.Kan
public import Geometry.SingularKan
public import WeakUnits.SmallKanReplacement
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-! # Realization and singular simplices for the combinatorial model -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open MonoidalCategory Pasting
variable {X Y Z : Pasting.Simp} {A B : TopCat.{0}}

abbrev space (X : Pasting.Simp) : TopCat.{0} := SSet.toTop.obj (diagram X)
abbrev realize (f : Pasting.Map X Y) : space X ⟶ space Y := SSet.toTop.map (arrow f)
abbrev singular (B : TopCat.{0}) := fromSet (TopCat.toSSet.obj B)

theorem singular_kan (B : TopCat.{0}) : KanObject (singular B) :=
  @kan_fromSet (TopCat.toSSet.obj B) (HornGeometry.singularKan B)

def adj (X : Pasting.Simp) (B : TopCat.{0}) :
    Pasting.Map X (singular B) ≃ (space X ⟶ B) :=
  (targetEquiv _ _).trans (sSetTopAdj.homEquiv _ _).symm

theorem adj_pre (f : Pasting.Map X Y) (u : Pasting.Map Y (singular B)) :
    adj X B (f.thenMap u) = realize f ≫ adj Y B u :=
  sSetTopAdj.homEquiv_naturality_left_symm (arrow f) (targetEquiv _ _ u)

theorem adj_post (u : Pasting.Map X (singular A)) (g : A ⟶ B) :
    adj X B (u.thenMap (extract (TopCat.toSSet.map g))) = adj X A u ≫ g :=
  sSetTopAdj.homEquiv_naturality_right_symm (targetEquiv _ _ u) g

def adj_cylinder {f g : Pasting.Map X (singular B)} (h : Pasting.Homotopy f g) :
    TopCat.Homotopy (adj X B f) (adj X B g) := by
  let H := homotopy h
  have d := Prism.realizeCylinder (H.h ≫ (counit _).hom)
  rw [← Category.assoc,← Category.assoc,H.h₀,H.h₁] at d
  exact d

theorem adj_homotopic {f g : Pasting.Map X (singular B)} (h : Pasting.Homotopic f g) :
    ContinuousMap.Homotopic (adj X B f).hom (adj X B g).hom := by
  induction h with
  | step e => exact ⟨adj_cylinder e⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih j => exact ih.trans j

theorem realize_homotopic {f g : Pasting.Map X Y} (h : Pasting.Homotopic f g) :
    ContinuousMap.Homotopic (realize f).hom (realize g).hom := by
  induction h with
  | step e => exact ⟨Prism.realizeHomotopy (homotopy e)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih j => exact ih.trans j

end
end WeakUnits.Geometry
