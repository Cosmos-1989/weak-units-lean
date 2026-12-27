module
public import WeakUnits.PrincipalReduction
public import WeakUnits.FreeSubdivisions

@[expose] public section

/-! # Dimension-preserving presentations in every skeleton of the free category -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

open Dimension
namespace Computad
variable {P : Rules} {Z : Three P} (C : Computad Z)

theorem dimensions₁ : Effective C.graph.nerve₁ :=
  fun _ h => C.graph.preserve₁ h

theorem raised₁ : Effective C.one :=
  Effective.raise (Effective.raise (Effective.raise (C.dimensions₁)))

theorem dimensions₂ : Effective C.nerve₂ :=
  fun _ h => C.preserve₂ h

theorem raised₂ : Effective C.two :=
  Effective.raise (Effective.raise (C.dimensions₂))

theorem dimensions₃ : Effective C.nerve₃ :=
  fun _ h => C.preserve₃ h

theorem raised₃ : Effective C.three :=
  Effective.raise (C.dimensions₃)

end Computad

namespace FreeTower
variable (X : FreeTower)

theorem effective₁ : Effective X.nerve₁ :=
  Effective.pull X.model.dimensions₁ X.present₁.iso

theorem effective₁_four : Effective X.L :=
  Effective.pull X.model.raised₁ X.pathsIso.target

theorem recognizes₁ {z} (a : X.nerve₁.obj z) :
    OnGenerators X.nerve₁ a ↔ Nondegenerate (Support.thetaSystem 1) X.nerve₁ a :=
  Effective.check X.effective₁ a

theorem arrows₁ {z} (a : X.nerve₁.obj z) :
    OnGenerators X.nerve₁ a ↔ OnArrows X.nerve₁ a :=
  Effective.composites X.effective₁ a

theorem effective₂ : Effective X.nerve₂ :=
  Effective.pull X.model.dimensions₂ X.present₂.iso

theorem effective₂_four : Effective X.H :=
  Effective.pull X.model.raised₂ X.planeIso.target

theorem recognizes₂ {z} (a : X.nerve₂.obj z) :
    OnGenerators X.nerve₂ a ↔ Nondegenerate (Support.thetaSystem 2) X.nerve₂ a :=
  Effective.check X.effective₂ a

theorem arrows₂ {z} (a : X.nerve₂.obj z) :
    OnGenerators X.nerve₂ a ↔ OnArrows X.nerve₂ a :=
  Effective.composites X.effective₂ a

theorem effective₃ : Effective X.nerve₃ :=
  Effective.pull X.model.dimensions₃ X.present₃.iso

theorem effective₃_four : Effective X.T :=
  Effective.pull X.model.raised₃ X.spaceIso.target

theorem recognizes₃ {z} (a : X.nerve₃.obj z) :
    OnGenerators X.nerve₃ a ↔ Nondegenerate (Support.thetaSystem 3) X.nerve₃ a :=
  Effective.check X.effective₃ a

theorem arrows₃ {z} (a : X.nerve₃.obj z) :
    OnGenerators X.nerve₃ a ↔ OnArrows X.nerve₃ a :=
  Effective.composites X.effective₃ a

/-- Lemma 5.2 for every set of generators and every sequence of
free strict extensions, as presheaves on the common ambient site. -/
theorem lemma_5_2 : Classification X.L ∧ Classification X.H ∧ Classification X.T :=
  ⟨Effective.classification X.effective₁_four,Effective.classification X.effective₂_four,
    Effective.classification X.effective₃_four⟩

end FreeTower

end
end WeakUnits.Rewriting
