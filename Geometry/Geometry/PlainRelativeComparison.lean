module
public import Geometry.PlainClosedFamilies

@[expose] public section

/-! # Theorem 11.2 for the actual composites of the two strict maps with the given labels -/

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

variable {A : Fin 2 → Four.{0}}

abbrev plain (P : Four.{0}) := nerve (nerve₄ P)

def attached (P : Four.{0}) (R : Pre (siteCat 4)) :
    AtThree.FullLabels P R ≃ (plain P ⟶ target R) :=
  Prescribed.labels (emptyEnd _) R

def endpoints (a : ∀ j, StrictMap P (A j)) (p : ∀ j, plain (A j) ⟶ target R)
    (j : Fin 2) : plain P ⟶ target R :=
  action (on₄ (a j)) ≫ p j

theorem theorem_11_2 (p : ∀ j, plain (A j) ⟶ target R)
    {T : Pre (Theta.theta 4)} (u : Presents T R) (k : Outer.CompleteSegal T)
    (z : Rect.Multi.Top T)
    (c : ∀ j, PureRows.Comparison u ((attached (A j) R).symm (p j))) :
    (∀ {O : Type} {E : (objects O).Ends → Type} (a : ∀ j, StrictMap (free₁ E) (A j)),
      AllRegions (letters₁ E) (height₁ R E) (endpoints a p)) ∧
    (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      (a : ∀ j, StrictMap (free₂ G) (A j)),
      AllRegions (letters₂ G) (height₂ R G) (endpoints a p)) ∧
    ∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      {K : (Cells.free (PathCode.paths E).next G).Ends → Type}
      (a : ∀ j, StrictMap (free₃ K) (A j)),
      AllRegions (letters₃ K) (height₃ R K) (endpoints a p) := by
  let b := fun j => (attached (A j) R).symm (p j)
  obtain ⟨s,t,r⟩ := Extension.theorem_11_2 b u k z c
  have m : p = fun j => attached (A j) R (b j) :=
    funext fun j => ((attached (A j) R).apply_symm_apply _).symm
  rw [m]
  exact ⟨fun a => all_regions _ _ (emptyEnd _) (fun j => (on₄ (a j)).seq (b j)) (s a),
    fun a => all_regions _ _ (emptyEnd _) (fun j => (on₄ (a j)).seq (b j)) (t a),
    fun a => all_regions _ _ (emptyEnd _) (fun j => (on₄ (a j)).seq (b j)) (r a)⟩

end Prescribed
end
end WeakUnits.Geometry.Sites
