module
public import Geometry.PlainRelativeComparison

@[expose] public section

/-! # Two-cell assignments on an arbitrary ordinary subpresheaf of the strict nerve -/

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

abbrev piece (D : Subfunctor (underlying (nerve₄ P))) : Part (nerve₄ P) :=
  (subobjects (emptyEnd _)).symm D

theorem inside {A : Part (nerve₄ P)} {D : Subfunctor (underlying (nerve₄ P))}
    (i : sub A ≤ D) : Below A (piece D) := by
  apply (sub_le (emptyEnd _)).mp
  have e : sub (piece D) = D := (subobjects (emptyEnd _)).apply_symm_apply D
  rw [e]
  exact i

abbrev scene (D : Part (nerve₄ (free₂ G))) :
    domain D ⟶ target R :=
  vertices (emptyPart (emptyEnd _) D) R (onPart D (fourScene a))

theorem restricted_scene (D : Part (nerve₄ (free₂ G))) (l : AtThree.FullLabels P R)
    (f : StrictMap (free₂ G) P) :
    scene (input l f) D = embedding D ≫ action (on₄ f) ≫ attached P R l := by
  unfold scene
  rw [scene_eq]
  exact prescribed (emptyEnd _) (emptyPart (emptyEnd _) D) (on₄ f) l

abbrev restrictTrack {A B : Part (nerve₄ P)} (v : Below A B)
    (g : tensorValue (domain B) Δ[1] ⟶ target R) :=
  paramMap (includePart v) (𝟙 Δ[1]) ≫ g

theorem same_track {A B : Part (nerve₄ P)} (v : Below A B)
    {g t : (Site.space B R).obj 1}
    (s : restrictTrack v (tracks (emptyPart (emptyEnd _) B) R g) =
      restrictTrack v (tracks (emptyPart (emptyEnd _) B) R t)) :
    (select R v).app g = (select R v).app t :=
  (tracks (emptyPart (emptyEnd _) A) R).injective s

end Prescribed
end
end WeakUnits.Geometry.Sites
