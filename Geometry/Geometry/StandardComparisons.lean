module
public import Geometry.RealizedStringNerve
public import Geometry.OrdinaryResults

@[expose] public section

/-! # Comparison on the ordinary localization and the full classifying diagram -/

namespace WeakUnits.Geometry.Strings
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
universe u v
variable {C D : Ordinary.Relative.{u,v}} {m n k l : ℕ}

open scoped Topology Topology.Homotopy
open Rezk.Kan (Resolved)
variable {A B : Ordinary.Relative.{1,0}} [(weak A).IsMultiplicative] [(weak B).IsMultiplicative]
    {F : Ordinary.RelFun A B}

open Cells Cells.Native
open Ordinary (RelFun LocalizedInverses)
open Tamsamani.Recursive.Essential (sets tupleSets)
open Theta.Positive.Rect.Multi (four truncated four_laws)
open Rewriting.Construction.Tower.Replacement (models weak_laws)
open Rezk.Kan.MG (theta_ids folded_ids tam_ids)

/-- Both comparisons of classifying diagrams are induced by the same two
functors that give inverse equivalences of the ordinary localizations. -/
structure Compared (F : RelFun A B) (G : RelFun B A) : Prop where
  localized : Categories.Comparison F G
  forward : RowEquivalence F
  backward : RowEquivalence G

theorem both {G : RelFun B A} (h : LocalizedInverses F G) : Compared F G :=
  ⟨Categories.all h,rows h.forward,rows h.backward⟩

scoped instance : (weak (Globular.source 4)).IsMultiplicative :=
  multiplicative Globular.source_laws (Globular.identities _)

scoped instance : (weak models).IsMultiplicative :=
  multiplicative weak_laws theta_ids

scoped instance : (weak (truncated 4).source).IsMultiplicative :=
  multiplicative weak_laws theta_ids

scoped instance : (weak four).IsMultiplicative :=
  multiplicative four_laws (folded_ids _)

scoped instance : (weak Algebraic.source).IsMultiplicative :=
  multiplicative Algebraic.laws Algebraic.ids

scoped instance (n : ℕ) : (weak (sets.{0} n)).IsMultiplicative :=
  multiplicative (Tamsamani.Coordinates.Completion.sets_laws n) (tam_ids n)

scoped instance (n : ℕ) : (weak (tupleSets.{0} n)).IsMultiplicative :=
  multiplicative (Tamsamani.tuple_laws n) (Tamsamani.tuple_ids n)

scoped instance (n : ℕ) : (weak (Theta.Positive.Rect.Direct.models n)).IsMultiplicative :=
  multiplicative (Tamsamani.direct_laws n) (Tamsamani.direct_ids n)

theorem theorem_1_2 : Compared (Globular.realization 4) Globular.fromTheta :=
  both Globular.theta_inverses

theorem folded : Compared (Globular.folded 4) Globular.fromFolded :=
  both Globular.folded_inverses

theorem cellwise : Compared Algebraic.realize Algebraic.choose :=
  both Algebraic.theorem_1_2

theorem proposition_15_1 (n : ℕ) :
    ∃ (F : RelFun (tupleSets.{0} n) (Theta.Positive.Rect.Direct.models n))
      (G : RelFun (Theta.Positive.Rect.Direct.models n) (tupleSets.{0} n)),
      Tamsamani.DetectsWeak F ∧ Tamsamani.DetectsWeak G ∧ Compared F G := by
  obtain ⟨F,G,l,r,_,_,h⟩ := Tamsamani.proposition_15_1 n
  exact ⟨F,G,l,r,both h⟩

theorem corollary_15_2 : Compared (Globular.toSets 4) Globular.fromSets :=
  both Globular.sets_inverses

theorem intrinsic_corollary :
    ∃ (F : RelFun Algebraic.source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) Algebraic.source),
      Ordinary.DiagramInverses F G ∧ Compared F G := by
  obtain ⟨F,G,h,d⟩ := Algebraic.corollary_pair
  exact ⟨F,G,h,both d⟩

end
end WeakUnits.Geometry.Strings
