module
public import Geometry.PureChangeOfValues

@[expose] public section

/-! # Lemma 11.1 with both strict maps, the given pure target and the original path -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (PositiveFibrant ObjectPresentation Pure restrictFull)
noncomputable section
open Theta.Indexed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {N : System initial.{0} (site n)} {I : Type}
    {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}
namespace Original
open Changes
variable {Q : Four.{0}}

/-- The new path only needs to have an extension with the changed endpoints.
That extension supplies the compatibility on the right. -/
theorem lemma_11_1 (k : Complete X) (z : Truncated X) (u : Replacement X Z)
    (p : plain P ⟶ Z) (q : plain Q ⟶ Z) (l : Compares u k p) (r : Compares u k q)
    (a : StrictMap (free₂ G) P) (b : StrictMap (free₂ G) Q)
    (t : Values a) (s : Values b) (m : Related a t)
    {D : Subfunctor (underlying (nerve₄ (free₂ G)))}
    (i : sub (Extension.core (extend Z) G) ≤ D)
    {g h : tensorValue (domain (Extension.core (extend Z) G)) Δ[1] ⟶ Z}
    (e : induced p a (Extension.core (extend Z) G) = time _ 0 ≫ g)
    (f : induced q b (Extension.core (extend Z) G) = time _ 1 ≫ g)
    (same : paramMap (includePart (Extension.old (extend Z) G)) (𝟙 Δ[1]) ≫ g =
      paramMap (includePart (Extension.old (extend Z) G)) (𝟙 Δ[1]) ≫ h)
    (w : Joins (includePart (inside i)) h (induced p (Changes.change a t) (piece D))
      (induced q (Changes.change b s) (piece D))) :
    Joins (includePart (inside i)) g (induced p a (piece D)) (induced q b (piece D)) := by
  have hw := joins_post w (eqToHom (recover Z).symm)
  rw [after, after] at hw
  have j := Prescribed.lemma_11_1 (input (label p) a) (input (label q) b)
    (u.presents k) ((complete_iff _).mp k) ((truncated_iff _).mp z) l r t s m i
    (g := g ≫ eqToHom (recover Z).symm)
    (by rw [← before, e, Category.assoc]) (by rw [← before, f, Category.assoc])
    (by unfold restrictTrack; rw [← Category.assoc, same, Category.assoc]) hw
  have v := joins_post j (eqToHom (recover Z))
  rw [undo] at v
  rw [← as_given p a, ← as_given q b]
  exact v

end Original

end
end WeakUnits.Geometry.Sites.Prescribed
