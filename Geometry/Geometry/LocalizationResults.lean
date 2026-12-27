module
public import Geometry.LocalizedClassifiers
public import Geometry.StandardComparisons

@[expose] public section

/-! # Two-sided complete Segal and ordinary localization results on the specified functors -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Chain)
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {H Z : Diagram.{1}} {m n k : ℕ}

open Rezk.Kan hiding pre post
variable {K L : SSet.{1}}

open Strings (identification classifying push comparison)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

variable {F : RelFun C D} {G : RelFun D C}

open Cells Cells.Native
open Tamsamani.Recursive.Essential (tupleSets)
open scoped WeakUnits.Geometry.Strings

/-- Three mapping spaces, each with the specified inverse in the other direction. -/
structure RoundTrip (F : RelFun C D) (G : RelFun D C) : Prop where
  marked : ∀ {H : Diagram.{1}}, Complete H →
    Large.Path (𝟙 (Inverting C H)) (pullback G H ≫ pullback F H)
  strings : ∀ {H : Diagram.{1}}, Complete H →
    Large.Path (𝟙 (Mapping (classifying C) H)) (pre (push G) H ≫ pre (push F) H)
  completed : ∀ H : Diagram.{1},
    Large.Path (𝟙 (Mapping (localized C) H)) (pre (transport G) H ≫ pre (transport F) H)
  localized : tested.Q.map (push F) ≫ tested.Q.map (push G) = 𝟙 _

theorem roundTrip (d : MG.Paired F G) : RoundTrip F G :=
  ⟨inverting_inverse d,strings_inverse d,complete_inverse d,
    (tested.Q.map_comp _ _).symm.trans ((equalized d).trans (tested.Q.map_id _))⟩

structure Comparison (F : RelFun C D) (G : RelFun D C) : Prop where
  diagrams : Strings.Compared F G
  forward : RoundTrip F G
  backward : RoundTrip G F

theorem compared (d : Strings.Compared F G) : Comparison F G :=
  ⟨d,roundTrip d.localized.higher.higher,roundTrip (MG.Paired.swap d.localized.higher.higher)⟩

theorem theorem_1_2 : Comparison (Globular.realization 4) Globular.fromTheta :=
  compared Strings.theorem_1_2

theorem folded : Comparison (Globular.folded 4) Globular.fromFolded :=
  compared Strings.folded

theorem cellwise : Comparison Algebraic.realize Algebraic.choose :=
  compared Strings.cellwise

theorem proposition_15_1 (n : ℕ) :
    ∃ (F : RelFun (tupleSets.{0} n) (Theta.Positive.Rect.Direct.models n))
      (G : RelFun (Theta.Positive.Rect.Direct.models n) (tupleSets.{0} n)),
      Tamsamani.DetectsWeak F ∧ Tamsamani.DetectsWeak G ∧ Comparison F G := by
  obtain ⟨F,G,l,r,h⟩ := Strings.proposition_15_1 n
  exact ⟨F,G,l,r,compared h⟩

theorem corollary_15_2 : Comparison (Globular.toSets 4) Globular.fromSets :=
  compared Strings.corollary_15_2

theorem intrinsic_corollary :
    ∃ (F : RelFun Algebraic.source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) Algebraic.source),
      Ordinary.DiagramInverses F G ∧ Comparison F G := by
  obtain ⟨F,G,h,d⟩ := Strings.intrinsic_corollary
  exact ⟨F,G,h,compared d⟩

end
end WeakUnits.Geometry.Localization
