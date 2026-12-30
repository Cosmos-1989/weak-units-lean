module
public import Geometry.RealizedRestoration

@[expose] public section

/-! # Lemma 11.1 on the given tower and the given common pure target -/
namespace WeakUnits.Geometry.Sites.Prescribed.Universal
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (Pure)
noncomputable section
open Theta.Indexed Theta.Indexed.Computads
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Cell Closed sections)
open Theta.Positive.PureSite.Extension
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
open Domains (onPart)
open Inert (domain includePart)
variable {n : ℕ} {U : SetPre (siteCat n)} {V : Pre (siteCat n)}
    {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}
variable {B Q : Four.{0}} {O : Type}

open Adjoin CellLevel

/-- No closure under proper factors is needed. The changed extension
already supplies the compatibility on the right. -/
theorem lemma_11_1 (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (k : Complete X) (z : Truncated X) (u : Replacement X Z)
    (p : plain P ⟶ Z) (q : plain Q ⟶ Z) (l : Compares u k p) (r : Compares u k q)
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
  have hw := Original.joins_post w (eqToHom (recover Z).symm)
  rw [← value,← value] at hw
  have j := realize_restores
    (Adjoin.lemma_11_1 E F (label p) (label q) (u.presents k)
      ((complete_iff _).mp k) ((truncated_iff _).mp z) l r a b t s m)
    (old₂ E F (extend Z)) i (g := g ≫ eqToHom (recover Z).symm)
    (by rw [value,e,Category.assoc]) (by rw [value,f,Category.assoc])
    (by unfold restrictTrack; rw [← Category.assoc,same,Category.assoc]) hw
  rw [value,value] at j
  have v := Original.joins_post j (eqToHom (recover Z))
  rwa [Original.undo,Original.undo,Original.undo] at v

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
