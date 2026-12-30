module
public import Geometry.IntrinsicPairComparison

@[expose] public section

/-! # Theorem 11.2 on arbitrary free towers, with a common injective replacement -/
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
open Inert (domain includePart)
variable {n : ℕ} {U : SetPre (siteCat n)} {V : Pre (siteCat n)}
    {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}

open CellLevel Adjoin

/-- All degrees use the supplied skeleton, generators, projections and
proper-factor families. The free extensions are specified by their
outgoing universal property. -/
def OnFree (p : ∀ j, plain (A j) ⟶ Z) : Prop :=
  (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (a : ∀ j, StrictMap E.out (A j)),
    Extensions (E.base E.edges_atomic) (E.up₁ (extend Z)) (pair a p)) ∧
  (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (a : ∀ j, StrictMap F.out (A j)),
    Extensions (F.base (faces_atomic E F)) (up₂ E F (extend Z)) (pair a p)) ∧
  ∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (G : Adjoin at₃ F.out) (a : ∀ j, StrictMap G.out (A j)),
    Extensions (G.base (solids_atomic E F G)) (up₃ E F G (extend Z)) (pair a p)

theorem theorem_11_2 (k : Complete X) (t : Truncated X) (r : Replacement X Z)
    (p : ∀ j, plain (A j) ⟶ Z) (c : ∀ j, Compares r k (p j)) : OnFree p := by
  obtain ⟨s,f,v⟩ := Computads.theorem_11_2 (C := A) (fun j => label (p j))
    (r.presents k) ((complete_iff _).mp k) ((truncated_iff _).mp t) c
  exact ⟨fun E a => of_pair _ _ p a (s E a),
    fun E F a => of_pair _ _ p a (f E F a),
    fun E F G a => of_pair _ _ p a (v E F G a)⟩

theorem from_components (k : Complete X) (t : Truncated X) (r : Replacement X Z)
    (p : ∀ j, plain (A j) ⟶ Z) (c : ∀ j, ComponentComparison (label (p j))) : OnFree p :=
  theorem_11_2 k t r p (fun j => (components r k t (p j)).mpr (c j))

theorem common (k : Complete X) (t : Truncated X) :
    ∃ Z : Pure, ∃ r : Replacement X Z, ∀ {A : Fin 2 → Four.{0}}
      (p : ∀ j, plain (A j) ⟶ Z), (∀ j, Compares r k (p j)) → OnFree p := by
  obtain ⟨Z,⟨r⟩⟩ := exists_replacement k
  exact ⟨Z,r,fun p => theorem_11_2 k t r p⟩

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
