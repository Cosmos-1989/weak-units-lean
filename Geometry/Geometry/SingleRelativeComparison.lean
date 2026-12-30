module
public import Geometry.PureComparisonRegions
public import Geometry.FreeObstruction

@[expose] public section

/-! # Theorem 11.2 for the two given comparison maps into any pure injective replacement -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (PositiveFibrant ObjectPresentation Pure restrictFull)
noncomputable section
open Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {N : System initial.{0} (site n)} {I : Type}
    {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}
namespace SingleTarget
variable (r : Replacement X Z) (k : Complete X) (t : Truncated X)

theorem theorem_11_2 (p : ∀ j, plain (A j) ⟶ Z) (c : ∀ j, Compares r k (p j))
    (top : Truncated X) :
    (∀ {O : Type} {E : (objects O).Ends → Type} (a : ∀ j, StrictMap (free₁ E) (A j)),
      Regions (letters₁ E) (height₁ (extend Z) E) (pair a p)) ∧
    (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      (a : ∀ j, StrictMap (free₂ G) (A j)),
      Regions (letters₂ G) (height₂ (extend Z) G) (pair a p)) ∧
    ∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      {K : (Cells.free (PathCode.paths E).next G).Ends → Type}
      (a : ∀ j, StrictMap (free₃ K) (A j)),
      Regions (letters₃ K) (height₃ (extend Z) K) (pair a p) := by
  obtain ⟨a,b,d⟩ := Prescribed.theorem_11_2
    (A := A) (fun j => p j ≫ eqToHom (recover Z).symm) (r.presents k)
    ((complete_iff _).mp k) ((truncated_iff _).mp top) c
  refine ⟨fun f => regions _ _ _ (recover Z) ?_,fun f => regions _ _ _ (recover Z) ?_,
    fun f => regions _ _ _ (recover Z) ?_⟩
  · rw [← on_endpoints f p]
    exact a f
  · rw [← on_endpoints f p]
    exact b f
  rw [← on_endpoints f p]
  exact d f

include r k t in
theorem lemma_9_2 :
    (∀ {O : Type} (E : (objects O).Ends → Type) (p : Alphabet.Word (one E)),
      ¬ (letters₁ E).generated p → Extension.Obstruction p (Presents.lower₁ (extend Z)) 2) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type) (p : Alphabet.Word (two G)),
      ¬ (letters₂ G).generated p → Extension.Obstruction p (Presents.lower₂ (extend Z)) 1) ∧
    (∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
      (G : V.Ends → Type) (p : Alphabet.Word (three G)),
      ¬ (letters₃ G).generated p → Extension.Obstruction p (Presents.lower₃ (extend Z)) 0) :=
  Geometry.lemma_9_2 (r.presents k) ((complete_iff _).mp k) ((truncated_iff _).mp t)

end SingleTarget

end
end WeakUnits.Geometry.Sites.Prescribed
