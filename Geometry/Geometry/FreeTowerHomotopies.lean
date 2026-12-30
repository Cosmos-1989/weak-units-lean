module
public import Geometry.TowerLiftObstructions
public import Geometry.PrescribedObstructionMap
public import Geometry.PureComparisonInput

@[expose] public section

/-! # Lemma 9.2 for endpoint maps on the ordinary presentation diagrams -/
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

open LocalExtension

def WithMaps (R : Pre (siteCat 4)) : Prop :=
  (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) p, ¬ E.generator p →
    OnMaps p (Presents.lower₁ R) 2) ∧
  (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out) p,
    ¬ F.generator p → OnMaps p (Presents.lower₂ R) 1) ∧
  ∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (G : Adjoin at₃ F.out) p, ¬ G.generator p → OnMaps p (Presents.lower₃ R) 0

theorem with_maps (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T) :
    WithMaps R := by
  obtain ⟨e,f,g⟩ := lemma_9_2 u k z
  exact ⟨fun E p h => on_maps ((e E).colimit p h),fun E F p h => on_maps ((f E F).colimit p h),
    fun E F G p h => on_maps ((g E F G).colimit p h)⟩

open Sites Sites.Prescribed

theorem from_replacement {X : Full (theta 4)} {Z : Diagrams.Pure}
    (k : Complete X) (t : Truncated X) (u : Replacement X Z) : WithMaps (extend Z) :=
  with_maps (u.presents k) ((complete_iff _).mp k) ((truncated_iff _).mp t)

end
end WeakUnits.Geometry.FreeTowers
