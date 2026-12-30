module
public import WeakUnits.ColimitPathCriterion
public import WeakUnits.FreeObstruction

@[expose] public section

/-! # Lemma 9.2 for the actual ordinary colimits in all three degrees -/
namespace WeakUnits.Cells.Native.FreeSource
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagram Plane.PathCode
open Rewriting Rewriting.Incidence
noncomputable section
open PureSite.Term (Cell Factor)
variable {n : Nat} {P : SetPre (siteCat n)}

def LocalObstruction (p : Cell P) (Y : Pre (siteCat n)) (r : Nat) : Prop :=
  (∃ A : Term.Step p, ∀ q, A.old q ↔ Factor P q p) ∧
  (∃ i, Obstruction.Connected (Term.presentations p).Hom i) ∧
  ∀ (A : Term.Step p) (e : Fin 2 → (space (full A.collected) Y).obj 0)
    (g : (space A.boundaryPart Y).obj 1)
    (h : ∀ j, (select Y (top A.boundaryPart)).app (e j) = Pasting.Arc.atEnd g j),
      Term.Colimit.Criterion A e g h r

theorem local_obstruction {N : System initial.{0} (site n)} {I : Type} (L : Alphabet N I)
    {p : Alphabet.Word N} (w : ¬ L.generated p)
    {Y : Pre (siteCat n)} {r : Nat} (k : PureSite.Target (r+1) Y)
    (a : 1 < r → Nonempty (Bar.Contracts (Term.presentations p))) :
    LocalObstruction p Y r := by
  obtain ⟨i,v⟩ := L.components p w
  exact ⟨(obstruction_at L w k a).1,⟨i,v⟩,fun A e g h => Term.Colimit.criterion A e g h k v a⟩

theorem colimit_lemma_9_2 {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T) :
    (∀ {O : Type} (E : (objects O).Ends → Type) (p : Alphabet.Word (one E)),
      ¬ (letters₁ E).generated p → LocalObstruction p (Presents.lower₁ R) 2) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type) (p : Alphabet.Word (two G)),
      ¬ (letters₂ G).generated p → LocalObstruction p (Presents.lower₂ R) 1) ∧
    (∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
      (G : V.Ends → Type) (p : Alphabet.Word (three G)),
      ¬ (letters₃ G).generated p → LocalObstruction p (Presents.lower₃ R) 0) :=
  ⟨fun E p h => local_obstruction _ h (u.degree₁ k z) (fun _ => contracts₁ E p h),
    fun _ _ h => local_obstruction _ h (u.degree₂ k z) (by omega),
    fun _ _ h => local_obstruction _ h (u.degree₃ k z) (by omega)⟩

end
end WeakUnits.Cells.Native.FreeSource
