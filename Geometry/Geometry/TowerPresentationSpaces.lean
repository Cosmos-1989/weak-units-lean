module
public import Geometry.PresentationSpaces
public import WeakUnits.UniversalObstruction

@[expose] public section

/-! # Lemma 9.1 on the given free tower, before any fibrant replacement -/
namespace WeakUnits.Geometry.FreeTowers
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Cell PresentationData presentations)
open Theta.Indexed Theta.Indexed.Computads Theta.Indexed.CellLevel
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Native.Levels
open Adjoin
variable {n r : ℕ} {U : SetPre (siteCat n)} {Y : Pre (siteCat n)}
    {O : Type} {T : Pre (theta 4)} {R : Pre (siteCat 4)}

abbrev displayed {P : SetPre (siteCat n)} (p : Cell P) :=
  WeakUnits.Geometry.space (Bar.nerve (presentations p))

theorem lemma_9_1 (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (G : Adjoin at₃ F.out) :
    (∀ p, ¬ E.generator p →
      PathConnectedSpace (displayed p) ∧ ContractibleSpace (displayed p)) ∧
    (∀ p, ¬ F.generator p → PathConnectedSpace (displayed p)) ∧
    (∀ p, ¬ G.generator p → PathConnectedSpace (displayed p)) := by
  obtain ⟨a,b,c⟩ := Adjoin.lemma_9_1 E F G
  exact ⟨fun p h => ⟨connected_nerve (a p h).1,contracted_nerve (a p h).2.some⟩,
    fun p h => connected_nerve (b p h),fun p h => connected_nerve (c p h)⟩

end
end WeakUnits.Geometry.FreeTowers
