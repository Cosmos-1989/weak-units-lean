module
public import Geometry.SourceComparison

@[expose] public section

/-! # Theorem 11.2 on the pure nerve with both endpoints unchanged -/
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
namespace Original

def OnFree (p : ∀ j, plain (A j) ⟶ Z) :=
  (∀ {O : Type} {E : (objects O).Ends → Type} (a : ∀ j, StrictMap (free₁ E) (A j)),
    Relative (letters₁ E) (height₁ (extend Z) E) (pair a p)) ∧
  (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    (a : ∀ j, StrictMap (free₂ G) (A j)),
    Relative (letters₂ G) (height₂ (extend Z) G) (pair a p)) ∧
  ∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (Cells.free (PathCode.paths E).next G).Ends → Type}
    (a : ∀ j, StrictMap (free₃ K) (A j)),
    Relative (letters₃ K) (height₃ (extend Z) K) (pair a p)

theorem theorem_11_2 (k : Complete X) (t : Truncated X) (r : Replacement X Z)
    (p : ∀ j, plain (A j) ⟶ Z) (c : ∀ j, Compares r k (p j)) : OnFree p := by
  obtain ⟨a,b,d⟩ := SingleTarget.theorem_11_2 r k p c t
  exact ⟨fun q => relative _ _ (a q),fun q => relative _ _ (b q),fun q => relative _ _ (d q)⟩

theorem from_components (k : Complete X) (t : Truncated X) (r : Replacement X Z)
    (p : ∀ j, plain (A j) ⟶ Z) (c : ∀ j, ComponentComparison (label (p j))) : OnFree p :=
  theorem_11_2 k t r p (fun j => (components r k t (p j)).mpr (c j))

/-- The same injective target works simultaneously for all strict sources. -/
theorem common (k : Complete X) (t : Truncated X) :
    ∃ Z : Pure, ∃ r : Replacement X Z, ∀ {A : Fin 2 → Four.{0}}
      (p : ∀ j, plain (A j) ⟶ Z), (∀ j, Compares r k (p j)) → OnFree p := by
  obtain ⟨Z,⟨r⟩⟩ := exists_replacement k
  exact ⟨Z,r,fun p => theorem_11_2 k t r p⟩

end Original

end
end WeakUnits.Geometry.Sites.Prescribed
