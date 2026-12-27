module
public import Geometry.FoldedDiagrams
public import Geometry.LocalizationResults

@[expose] public section

/-! # Localization theorems with Mathlib categories of simplicial presheaves -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

open Ordinary (Relative RelFun DiagramInverses)
open Theta.Positive.Rect.Multi (diagrams)
open Rezk.Kan (RelativeIso)
open ObjectProperty (homMk)
variable {P : ObjectProperty (Full C)} {p : Pre C → Prop}

open Positive.Rect (product)
open Positive.Rect.Multi (truncated)
open SSet
variable {n : ℕ}

open Cells Cells.Native
open Tamsamani (DetectsWeak)

open Tamsamani.Recursive.Essential (tupleSets)
open scoped WeakUnits.Geometry.Strings
open WeakUnits.Geometry.Localization (Comparison compared)

scoped instance (P : ObjectProperty (Full C)) :
    (Categories.weak (models P)).IsMultiplicative :=
  Geometry.Strings.multiplicative (laws P) (identities P)

theorem theorem_1_2 : Comparison (realize 4) choose :=
  compared (Geometry.Strings.both (diagram_inverses.localize_both Globular.source_laws
    (laws _) (Globular.identities _) (identities _)))

theorem fold_comparison (n : ℕ) : Comparison (fold n) (unfoldModel n) :=
  compared (Geometry.Strings.both ((fold_inverse n).localize_both
    (laws _) (laws _) (identities _) (identities _)))

theorem folded_comparison : Comparison (folded 4) chooseFolded :=
  compared (Geometry.Strings.both (folded_inverse.localize_both Globular.source_laws
    (laws _) (Globular.identities _) (identities _)))

def intrinsic : RelFun Algebraic.source (thetaModels 4) :=
  Algebraic.realize.follow (theta_description 4).write

def chooseIntrinsic : RelFun (thetaModels 4) Algebraic.source :=
  (theta_description 4).parse.follow Algebraic.choose

theorem intrinsic_comparison : Comparison intrinsic chooseIntrinsic :=
  compared (Geometry.Strings.both
    ((Algebraic.theta_diagrams.comp (theta_description 4).diagrams_inverse).localize_both
      Algebraic.laws (laws _) Algebraic.ids (identities _)))

theorem proposition_15_1 (n : ℕ) :
    ∃ (F : RelFun (tupleSets.{0} n) (foldedModels n))
      (G : RelFun (foldedModels n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧ DiagramInverses G F ∧ Comparison F G := by
  obtain ⟨F,G,p,q,l,r⟩ := tamsamani n
  have h : DiagramInverses F G := ⟨fun _ u => l.pre u,r⟩
  exact ⟨F,G,p,q,h,⟨fun _ u => r.pre u,l⟩,compared (Geometry.Strings.both
    (h.localize_both (Tamsamani.tuple_laws _) (laws _) (Tamsamani.tuple_ids _) (identities _)))⟩

/-- A single factorization through Θ₄ and the four-fold diagrams. -/
theorem corollary_15_2 :
    ∃ (F : RelFun (foldedModels 4) (tupleSets.{0} 4))
      (G : RelFun (tupleSets.{0} 4) (foldedModels 4)),
      DetectsWeak F ∧ DetectsWeak G ∧ Comparison F G ∧
      Comparison ((realize 4).follow (fold 4) |>.follow F) (G.follow chooseFolded) := by
  obtain ⟨G,F,p,q,l,r⟩ := tamsamani 4
  have h : DiagramInverses F G := ⟨fun _ u => r.pre u,l⟩
  exact ⟨F,G,q,p,compared (Geometry.Strings.both
    (h.localize_both (laws _) (Tamsamani.tuple_laws _) (identities _) (Tamsamani.tuple_ids _))),
    compared (Geometry.Strings.both ((folded_inverse.comp h).localize_both Globular.source_laws
      (Tamsamani.tuple_laws _) (Globular.identities _) (Tamsamani.tuple_ids _)))⟩

end Sites

end
end WeakUnits.Geometry
