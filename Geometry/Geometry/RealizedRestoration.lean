module
public import Geometry.PureChangeTheorem
public import WeakUnits.UniversalChanges

@[expose] public section

/-! # Restoring the original homotopy on a specified subfunctor -/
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

abbrev localValue (a : (Site.space (full (nerve₄ B)) R).obj 0) (D : Part (nerve₄ B)) :=
  vertices (emptyPart (emptyEnd _) D) R (onPart D a)

theorem realize_restores {L M : Part (nerve₄ B)}
    {a b a' b' : (Site.space (full (nerve₄ B)) R).obj 0}
    (r : Restores L M a b a' b') (o : Below L M)
    {D : Subfunctor (underlying (nerve₄ B))} (i : sub M ≤ D)
    {g h : tensorValue (domain M) Δ[1] ⟶ target R}
    (e : localValue a M = time _ 0 ≫ g) (f : localValue b M = time _ 1 ≫ g)
    (same : restrictTrack o g = restrictTrack o h)
    (w : Joins (includePart (inside i)) h (localValue a' (piece D)) (localValue b' (piece D))) :
    Joins (includePart (inside i)) g (localValue a (piece D)) (localValue b (piece D)) := by
  let x := emptyPart (emptyEnd _) M
  let y := emptyPart (emptyEnd _) (piece D)
  obtain ⟨g,rfl⟩ := (tracks x R).surjective g
  obtain ⟨h,rfl⟩ := (tracks x R).surjective h
  apply (joins_iff x y (inside i) g _ _).mp
  exact r o (inside i)
    ((vertices x R).injective (e.trans (at_time x g 0)))
    ((vertices x R).injective (f.trans (at_time x g 1)))
    (same_track o same) ((joins_iff x y (inside i) h _ _).mpr w)

abbrev actual (p : plain P ⟶ Z) (a : StrictMap B P) (D : Part (nerve₄ B)) :=
  embedding D ≫ action (on₄ a) ≫ p

theorem value (p : plain P ⟶ Z) (a : StrictMap B P) (D : Part (nerve₄ B)) :
    localValue ((on₄ a).seq (label p)).label D = actual p a D ≫ eqToHom (recover Z).symm := by
  unfold localValue onPart
  rw [prescribed (emptyEnd _) (emptyPart (emptyEnd _) D) (on₄ a) (label p)]
  change embedding D ≫ action (on₄ a) ≫ attached P (extend Z) (label p) = _
  unfold actual label
  rw [Equiv.apply_symm_apply,Category.assoc,Category.assoc]

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
