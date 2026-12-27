module
public import Geometry.PresheafRepresentation
public import WeakUnits.DirectLocalization

@[expose] public section

/-! # Complete Θₙ and n-fold presheaves, including the Tamsamani comparison -/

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
open Ordinary (Zigzag)

theorem Describes.reverse (d : Describes P p) : DiagramInverses d.parse d.write := by
  unfold DiagramInverses
  rw [d.left,d.right]
  exact ⟨fun _ _ => .refl _,.refl _⟩

theorem Describes.detects (d : Describes P p) : DetectsWeak d.parse :=
  fun {F G} f => (pointwise_fibrant f.hom (d.fibrant F.property) (d.fibrant G.property)).symm

def fold (n : ℕ) : RelFun (thetaModels n) (foldedModels n) :=
  ((theta_description n).parse.follow (truncated n).toFold).follow (iterated_description n).write

def unfoldModel (n : ℕ) : RelFun (foldedModels n) (thetaModels n) :=
  ((iterated_description n).parse.follow (truncated n).fromFold).follow (theta_description n).write

theorem fold_inverse (n : ℕ) : DiagramInverses (fold n) (unfoldModel n) := by
  have h : DiagramInverses (truncated n).toFold (truncated n).fromFold :=
    ⟨fun _ u => .chain (truncated n).source_chain u,.chain (truncated n).target_chain (.identity _)⟩
  exact ((theta_description n).reverse.comp h).comp (iterated_description n).diagrams_inverse

def folded (n : ℕ) : RelFun (Globular.source n) (foldedModels n) :=
  (Globular.folded n).follow (iterated_description n).write

def chooseFolded : RelFun (foldedModels 4) (Globular.source 4) :=
  (iterated_description 4).parse.follow Globular.fromFolded

theorem factors (n : ℕ) : folded n = (realize n).follow (fold n) := rfl

theorem folded_inverse : DiagramInverses (folded 4) chooseFolded :=
  Globular.folded_diagrams.comp (iterated_description 4).diagrams_inverse

theorem tamsamani (n : ℕ) :
    ∃ (F : RelFun (tupleSets.{0} n) (foldedModels n))
      (G : RelFun (foldedModels n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ Zigzag (.identity _) (F.follow G) ∧
        Zigzag (.identity _) (G.follow F) := by
  have h := Tamsamani.proposition_diagrams n
  rw [Positive.Rect.Direct.models_eq] at h
  obtain ⟨F,G,p,q,⟨u⟩,_,_,⟨a⟩,⟨b⟩,⟨c⟩⟩ := h
  let d := iterated_description n
  have r : Zigzag (.identity _) (G.follow F) :=
    .join (.step a) (.join (.rev (.step b)) (.step c))
  refine ⟨F.follow d.write,d.parse.follow G,?_,?_,.step u,?_⟩
  · exact fun f => ⟨fun t => (p f).mp (d.relative_iso.reflects _ t),(F.follow d.write).weak f⟩
  · exact fun f => (q _).trans (d.detects f)
  have v := (r.pre d.parse).post d.write
  have e : d.parse.follow (.identity _) = d.parse := rfl
  rw [e,d.right] at v
  exact v

end Sites

end
end WeakUnits.Geometry
