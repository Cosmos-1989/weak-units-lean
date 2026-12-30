module
public import Geometry.PureAmbientExtension
public import Geometry.UniversalChangeTheorem

@[expose] public section

/-! # Lemma 11.1 for a target in the localized essential image -/
namespace WeakUnits.Geometry.Sites.Prescribed.Universal
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (Pure ObjectPresentation restrictFull)
open Theta.Indexed Theta.Indexed.Computads
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
noncomputable section
variable {n : ℕ} {Z : Pure}
    {K : SSet.{1}} {j : original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Cell Closed sections)
open Theta.Positive.PureSite.Extension
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
open Domains (onPart)
open Inert (domain includePart)
variable {P Q : Four.{0}} {O : Type}
open Adjoin CellLevel
/-- No closure under proper factors is needed. The changed extension
already supplies the compatibility on the right. -/
theorem change_from_image (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (v : IsLocalization (marked _) j) (hz : Inert.Injective Z) (d : PureAmbient.PresentedAt j Z)
    (p : plain P ⟶ Z) (q : plain Q ⟶ Z) (l : ComponentComparison (label p))
    (r : ComponentComparison (label q))
    (a : StrictMap F.out P) (b : StrictMap F.out Q)
    (t : F.NewValues a) (s : F.NewValues b) (m : F.EquivalentValues a t)
    {D : Subfunctor (underlying (nerve₄ F.out))}
    (i : sub (generating₂ E F (extend Z)) ≤ D)
    {g h : tensorValue (domain (generating₂ E F (extend Z))) Δ[1] ⟶ Z}
    (e : actual p a (generating₂ E F (extend Z)) = time _ 0 ≫ g)
    (f : actual q b (generating₂ E F (extend Z)) = time _ 1 ≫ g)
    (same : paramMap (includePart (old₂ E F (extend Z))) (𝟙 Δ[1]) ≫ g =
      paramMap (includePart (old₂ E F (extend Z))) (𝟙 Δ[1]) ≫ h)
    (w : Joins (includePart (inside i)) h (actual p (F.replaceFaces a t) (piece D))
      (actual q (F.replaceFaces b s) (piece D))) :
    Joins (includePart (inside i)) g (actual p a (piece D)) (actual q b (piece D)) := by
  obtain ⟨u⟩ := (PureAmbient.presented_iff v hz).mp d
  have hw := Original.joins_post w (eqToHom (recover Z).symm)
  rw [← value,← value] at hw
  have j := realize_restores
    (Adjoin.lemma_11_1 E F (label p) (label q) (presentation hz u)
      ((complete_iff _).mp u.complete) ((truncated_iff _).mp u.top)
      ((test hz u p).mpr l) ((test hz u q).mpr r) a b t s m)
    (old₂ E F (extend Z)) i (g := g ≫ eqToHom (recover Z).symm)
    (by rw [value,e,Category.assoc]) (by rw [value,f,Category.assoc])
    (by unfold restrictTrack; rw [← Category.assoc,same,Category.assoc]) hw
  rw [value,value] at j
  have v := Original.joins_post j (eqToHom (recover Z))
  rwa [Original.undo,Original.undo,Original.undo] at v

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
