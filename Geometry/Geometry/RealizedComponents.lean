module
public import Geometry.ConnectedNerves
public import Geometry.ComponentAction

@[expose] public section

/-! # Edge components and the path components of geometric realization -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace ComponentsOfSpace

open ZerothHomotopy

def labels (X : Pasting.Simp) : TopCat := @TopCat.of X.components ⊥

instance (X : Pasting.Simp) : DiscreteTopology (labels X) := ⟨rfl⟩

def read (X : Pasting.Simp) : Pasting.Map X (singular (labels X)) where
  app {n} s := ((labels X).toSSetObjEquiv (op ⦋n⦌)).symm
    (ContinuousMap.const _ (X.quotient.app s))
  natural f s := by
    apply ((labels X).toSSetObjEquiv _).injective
    ext p
    exact X.quotient.natural f s

def label (X : Pasting.Simp) := (adj X (labels X) (read X)).hom

theorem value (s : X.obj n) (p : Point n) :
    label X (atSimplex X s p) = X.quotient.app s := atSimplex_adj (read X) s p

theorem at_vertex (x : X.obj 0) : label X (vertex X x) = X.cls x :=
  (value x _).trans (X.quotient_zero _)

theorem constant {x y : space X} (h : Joined x y) : label X x = label X y := by
  obtain ⟨l⟩ := h
  have e := ((label X).continuous.comp l.continuous).isConst_of_preconnectedSpace 0 1
  simpa only [Function.comp_apply,l.source,l.target] using e

theorem edge_connected {x y : X.obj 0} (h : Components.Path X.edges x y) :
    Joined (vertex X x) (vertex X y) := by
  induction h with
  | step e =>
    obtain ⟨s,rfl,rfl⟩ := e
    rw [← end_vertex,← end_vertex]
    exact (PathConnectedSpace.joined _ _).map (atSimplex X s).continuous
  | rev _ ih => exact ih.symm
  | concat _ _ ih jh => exact ih.trans jh

theorem joined_iff {x y : X.obj 0} : Joined (vertex X x) (vertex X y) ↔ X.cls x = X.cls y :=
  ⟨fun h => (at_vertex x).symm.trans ((constant h).trans (at_vertex y)),
    fun e => edge_connected (Quotient.exact e)⟩

def homeomorphism (X : Pasting.Simp) : ZerothHomotopy (space X) ≃ₜ labels X where
  toFun := ZerothHomotopy.lift (label X) (fun _ _ h => constant ⟨h⟩)
  invFun := Quotient.lift (s := Components.classes X.edges) (fun x => ZerothHomotopy.mk (vertex X x))
    (fun _ _ h => ZerothHomotopy.sound (edge_connected h).somePath)
  left_inv x := by
    obtain ⟨x,rfl⟩ := mk_surjective x
    obtain ⟨n,s,p,rfl⟩ := simplex_surjective x
    dsimp only [ZerothHomotopy.lift_mk]
    rw [value]
    exact ZerothHomotopy.sound (corner_joined s 0 p).somePath
  right_inv x := by
    obtain ⟨x⟩ := x
    exact at_vertex x
  continuous_toFun := ZerothHomotopy.isQuotientMap_mk.continuous_iff.mpr (label X).continuous
  continuous_invFun := continuous_of_discreteTopology

theorem natural (f : Pasting.Map X Y) (x : ZerothHomotopy (space X)) :
    homeomorphism Y (Based.components (realize f).hom x) =
      f.components (homeomorphism X x) := by
  obtain ⟨x,rfl⟩ := mk_surjective x
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective x
  change label Y (realize f (atSimplex X s p)) = f.components (label X (atSimplex X s p))
  rw [atSimplex_map,value,value]
  exact f.quotient_natural s

end ComponentsOfSpace

end
end WeakUnits.Geometry
