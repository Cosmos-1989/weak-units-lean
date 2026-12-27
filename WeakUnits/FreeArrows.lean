module
public import WeakUnits.FreeTower
public import WeakUnits.SubdivisionTypes

@[expose] public section

/-! # Reading arbitrary free arrows and recognizing genuine composites -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

abbrev nerve₁ := (((X.L.pull (Reduction.top 3).i).pull (Reduction.top 2).i).pull (Reduction.top 1).i)
abbrev Arrow₁ := X.nerve₁.obj (topGlobe 1).obj
def genuine₁ (x : X.Arrow₁) := ¬ ∃ b, X.l.app (x := disk₁) b = x
def composite₁ (x : X.Arrow₁) := X.genuine₁ x ∧ ∀ i, X.t i ≠ x

def present₁ : PresentationAt X.model.pathStep X.nerve₁
    (fun x => ∃ b, X.l.app (x := disk₁) b = x) X.t :=
  X.pathsIso.presentation.restrict.restrict.restrict

abbrev read₁ (x : X.Arrow₁) : X.model.graph.Globe₁ := X.present₁.iso.to.app x

theorem old₁ (x : X.Arrow₁) : X.genuine₁ x ↔
    ¬ X.model.graph.grade₁.lower.has (x := (topGlobe 1).obj) (X.read₁ x) :=
  not_congr (X.present₁.old x).symm

theorem fresh₁ (x : X.Arrow₁) : X.composite₁ x ↔
    ¬ X.model.graph.edges.generated.has (x := (topGlobe 1).obj) (X.read₁ x) := by
  rw [show X.model.graph.edges.generated.has (x := (topGlobe 1).obj) (X.read₁ x) ↔
    (∃ b, X.l.app (x := disk₁) b = x) ∨ ∃ i, X.t i = x from
    X.present₁.domain (topGlobe 1).globe x]
  exact ⟨fun ⟨h,u⟩ a => a.elim h fun ⟨i,e⟩ => u i e,
    fun h => ⟨fun a => h (.inl a),fun i e => h (.inr ⟨i,e⟩)⟩⟩

theorem nd₁ (x : X.Arrow₁) (a : X.genuine₁ x) :
    Nondegenerate (Support.thetaSystem 1) X.nerve₁ x := by
  rw [← X.present₁.iso.left x]
  exact Fibre.nd_image X.present₁.iso.symm _ (X.model.graph.grade₁.reduced X.model.graph.located₁ _ ((X.old₁ x).mp a))

theorem rigid₁ (x : X.Arrow₁) : Fibre.Rigid X.nerve₁ x :=
  Fibre.rigidity X.present₁.iso rfl (Incidence.WordFibre.rigid (X.read₁ x))

abbrev nerve₂ := ((X.H.pull (Reduction.top 3).i).pull (Reduction.top 2).i)
abbrev Arrow₂ := X.nerve₂.obj (topGlobe 2).obj
def genuine₂ (x : X.Arrow₂) := ¬ ∃ b, X.m.app (x := disk₂) b = x
def composite₂ (x : X.Arrow₂) := X.genuine₂ x ∧ ∀ i, X.s i ≠ x

def present₂ : PresentationAt X.model.planeStep X.nerve₂
    (fun x => ∃ b, X.m.app (x := disk₂) b = x) X.s :=
  X.planeIso.presentation.restrict.restrict

abbrev read₂ (x : X.Arrow₂) : X.model.Globe₂ := X.present₂.iso.to.app x

theorem old₂ (x : X.Arrow₂) : X.genuine₂ x ↔
    ¬ X.model.grade₂.lower.has (x := (topGlobe 2).obj) (X.read₂ x) :=
  not_congr (X.present₂.old x).symm

theorem fresh₂ (x : X.Arrow₂) : X.composite₂ x ↔
    ¬ X.model.boxes.generated.has (x := (topGlobe 2).obj) (X.read₂ x) := by
  rw [show X.model.boxes.generated.has (x := (topGlobe 2).obj) (X.read₂ x) ↔
    (∃ b, X.m.app (x := disk₂) b = x) ∨ ∃ i, X.s i = x from
    X.present₂.domain (topGlobe 2).globe x]
  exact ⟨fun ⟨h,u⟩ a => a.elim h fun ⟨i,e⟩ => u i e,
    fun h => ⟨fun a => h (.inl a),fun i e => h (.inr ⟨i,e⟩)⟩⟩

theorem nd₂ (x : X.Arrow₂) (a : X.genuine₂ x) :
    Nondegenerate (Support.thetaSystem 2) X.nerve₂ x := by
  rw [← X.present₂.iso.left x]
  exact Fibre.nd_image X.present₂.iso.symm _ (X.model.grade₂.reduced X.model.located₂ _ ((X.old₂ x).mp a))

theorem rigid₂ (x : X.Arrow₂) : Fibre.Rigid X.nerve₂ x :=
  Fibre.rigidity X.present₂.iso rfl (Computad.PlanarFibre.rigid (X.read₂ x))

abbrev nerve₃ := (X.T.pull (Reduction.top 3).i)
abbrev Arrow₃ := X.nerve₃.obj (topGlobe 3).obj
def genuine₃ (x : X.Arrow₃) := ¬ ∃ b, X.k.app (x := disk₃) b = x
def composite₃ (x : X.Arrow₃) := X.genuine₃ x ∧ ∀ i, X.u i ≠ x

def present₃ : PresentationAt X.model.spaceStep X.nerve₃
    (fun x => ∃ b, X.k.app (x := disk₃) b = x) X.u :=
  X.spaceIso.presentation.restrict

abbrev read₃ (x : X.Arrow₃) : X.model.Globe₃ := X.present₃.iso.to.app x

theorem old₃ (x : X.Arrow₃) : X.genuine₃ x ↔
    ¬ X.model.grade₃.lower.has (x := (topGlobe 3).obj) (X.read₃ x) :=
  not_congr (X.present₃.old x).symm

theorem fresh₃ (x : X.Arrow₃) : X.composite₃ x ↔
    ¬ X.model.cubes.generated.has (x := (topGlobe 3).obj) (X.read₃ x) := by
  rw [show X.model.cubes.generated.has (x := (topGlobe 3).obj) (X.read₃ x) ↔
    (∃ b, X.k.app (x := disk₃) b = x) ∨ ∃ i, X.u i = x from
    X.present₃.domain (topGlobe 3).globe x]
  exact ⟨fun ⟨h,u⟩ a => a.elim h fun ⟨i,e⟩ => u i e,
    fun h => ⟨fun a => h (.inl a),fun i e => h (.inr ⟨i,e⟩)⟩⟩

theorem nd₃ (x : X.Arrow₃) (a : X.genuine₃ x) :
    Nondegenerate (Support.thetaSystem 3) X.nerve₃ x := by
  rw [← X.present₃.iso.left x]
  exact Fibre.nd_image X.present₃.iso.symm _ (X.model.grade₃.reduced X.model.located₃ _ ((X.old₃ x).mp a))

theorem rigid₃ (x : X.Arrow₃) : Fibre.Rigid X.nerve₃ x :=
  Fibre.rigidity X.present₃.iso rfl (Computad.SpatialFibre.rigid (X.read₃ x))

end FreeTower

end
end WeakUnits.Rewriting
