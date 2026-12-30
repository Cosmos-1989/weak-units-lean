module
public import WeakUnits.FreePresentationData
public import WeakUnits.GradedObstruction

@[expose] public section

/-! # Lemma 9.2 on the nerve of an arbitrary free tower -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily)
namespace Adjoin
open Assignment Canonical
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out) (Z : Adjoin at₃ Y.out)
open Positive.PureSite.Term (HasRoutes PresentationData presentations)

/-- The two versions use the identical term and the identical pure
presentation of the target. In particular the endpoint maps and path
can be specified directly on the colimit pair. -/
def Tests (G : Cell U → Prop) (Y : Pre (siteCat n)) (r : Nat) :=
  ∀ p, ¬ G p → ObstructionAt p Y r ∧ LocalObstruction p Y r

def InThreeDegrees (R : Pre (siteCat 4)) : Prop :=
  (∀ {O : Type} (X : Adjoin at₁ (onObjectsOnly O)),
    Tests X.generator (Presents.lower₁ R) 2) ∧
  (∀ {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out),
    Tests Y.generator (Presents.lower₂ R) 1) ∧
  ∀ {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)
    (Z : Adjoin at₃ Y.out), Tests Z.generator (Presents.lower₃ R) 0

theorem lemma_9_2 {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T) :
    InThreeDegrees R :=
  ⟨fun E p h => E.edges_data.obstruction _ h (u.degree₁ k z) (fun _ => rfl),
    fun E F p h => (faces_data E F).obstruction _ h (u.degree₂ k z) (by omega),
    fun E F G p h => (solids_data E F G).obstruction _ h (u.degree₃ k z) (by omega)⟩

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
