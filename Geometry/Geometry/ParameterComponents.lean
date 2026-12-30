module
public import Geometry.DiagramEndpoints
public import Geometry.LargeHomotopies
public import Geometry.ArrowFunctoriality

@[expose] public section

/-! # Components of internal homs detect simplicial homotopies -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
open Joyal (directed directedEquiv directed_end)
open Joyal.Prism (endAt)
open Large (Path)

theorem path_edge {a b : (diagrams K X) _⦋0⦌} (e : (diagrams K X).Edge a b) :
    Path ((vertices K X).symm a) ((vertices K X).symm b) := by
  obtain ⟨p,h⟩ := (directedEquiv K X).surjective e.edge
  change directed p = _ at h
  have l : endAt _ 0 ≫ p = (vertices K X).symm a :=
    (vertices K X).eq_symm_apply.mpr ((directed_end _ 0).symm.trans (h ▸ e.src_eq))
  have r : endAt _ 1 ≫ p = (vertices K X).symm b :=
    (vertices K X).eq_symm_apply.mpr ((directed_end _ 1).symm.trans (h ▸ e.tgt_eq))
  refine .rel _ _ ⟨⟨(β_ K Δ[1]).hom ≫ p,l,r,?_⟩⟩
  ext _ z
  exact False.elim z.1.property

def component (f : K ⟶ X) : π₀ (diagrams K X) := π₀.mk (vertices K X f)

theorem component_path {f g : K ⟶ X} (h : component f = component g) : Path f g := by
  have e {a b : (diagrams K X) _⦋0⦌} (u : π₀.mk (X := diagrams K X) a = π₀.mk b) :
      Path ((vertices K X).symm a) ((vertices K X).symm b) := by
    rw [π₀.mk_eq_mk_iff] at u
    induction u with
    | rel _ _ k => exact path_edge k.some
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ p q => exact .trans _ _ _ p q
  simpa only [Equiv.symm_apply_apply] using e (a := vertices _ _ f) (b := vertices _ _ g) h

theorem component_post (f : K ⟶ X) (g : X ⟶ Y) :
    SSet.mapπ₀ ((ihom K).map g) (component f) = component (f ≫ g) := by
  rw [component,component,SSet.mapπ₀_mk,Joyal.vertices_post]

end
end WeakUnits.Geometry.Rectangular.Parameters
