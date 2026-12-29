module
public import Geometry.PlainTwoCellInputs

@[expose] public section

/-! # Lemma 11.1 for genuine homotopies on any subfunctor containing the initial domain -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

open Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {N : System initial.{0} (site n)} {I : Type}
    {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {P : Four.{0}}

open Extension (fourScene)
open Domains (onPart)
variable (a b : StrictInput G R)

theorem lemma_11_1 {T : Pre (theta 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (l : PureRows.Comparison u a.label) (r : PureRows.Comparison u b.label)
    (t : a.Assignment) (s : b.Assignment) (m : a.equivalent t)
    {D : Subfunctor (underlying (nerve₄ (free₂ G)))}
    (i : sub (Extension.core R G) ≤ D)
    {g h : tensorValue (domain (Extension.core R G)) Δ[1] ⟶ target R}
    (e : scene a (Extension.core R G) = time _ 0 ≫ g)
    (f : scene b (Extension.core R G) = time _ 1 ≫ g)
    (same : restrictTrack (Extension.old R G) g = restrictTrack (Extension.old R G) h)
    (w : Joins (includePart (inside i)) h (scene (a.replace t) (piece D))
      (scene (b.replace s) (piece D))) :
    Joins (includePart (inside i)) g (scene a (piece D)) (scene b (piece D)) := by
  let x := emptyPart (emptyEnd _) (Extension.core R G)
  let y := emptyPart (emptyEnd _) (piece D)
  obtain ⟨g,rfl⟩ := (tracks x R).surjective g
  obtain ⟨h,rfl⟩ := (tracks x R).surjective h
  apply (joins_iff x y (inside i) g _ _).mp
  exact Extension.lemma_11_1 a b u k z l r t s m (inside i)
    ((vertices x R).injective (e.trans (at_time x g 0)))
    ((vertices x R).injective (f.trans (at_time x g 1)))
    (same_track (Extension.old R G) same)
    ((joins_iff x y (inside i) h _ _).mpr w)

end Prescribed
end
end WeakUnits.Geometry.Sites
