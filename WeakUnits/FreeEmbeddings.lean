module
public import WeakUnits.SkeletonEmbedding
public import WeakUnits.FreeDimensions
public import WeakUnits.ComputadGeometry

@[expose] public section

/-! # Active embeddings of the free skeletons in the common four-dimensional nerve -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Dimension Ambient CutMaps

theorem active₁ : ActiveEmbedding X.l :=
  X.pathsIso.embedding (NerveStep.Detects.embedding X.model.pathGeometry.detect).up.up.up

theorem active₂ : ActiveEmbedding X.m :=
  X.planeIso.embedding (NerveStep.Detects.embedding X.model.planeGeometry.detect).up.up

theorem active₃ : ActiveEmbedding X.k :=
  X.spaceIso.embedding (NerveStep.Detects.embedding X.model.spaceGeometry.detect).up

theorem active₁₃ : ActiveEmbedding (X.m.seq X.k) := X.active₂.seq X.active₃

theorem active₀₃ : ActiveEmbedding (X.l.seq (X.m.seq X.k)) := X.active₁.seq X.active₁₃

abbrev Top := X.T.obj (topGlobe 4).obj

def ambient₁ (x : X.Arrow₁) : X.Top :=
  X.k.app (X.m.app (raise X.L (raise (lower X.L) (raise (lower (lower X.L)) x))))

def ambient₂ (x : X.Arrow₂) : X.Top :=
  X.k.app (raise X.H (raise (lower X.H) x))

def ambient₃ (x : X.Arrow₃) : X.Top := raise X.T x

theorem inj₁ : Function.Injective X.ambient₁ := by
  intro a b h
  exact raise_injective _ (raise_injective _ (raise_injective _ (X.active₁₃.inject h)))

theorem inj₂ : Function.Injective X.ambient₂ := by
  intro a b h
  exact raise_injective _ (raise_injective _ (X.active₃.inject h))

theorem inj₃ : Function.Injective X.ambient₃ := raise_injective _

end FreeTower

end
end WeakUnits.Rewriting
