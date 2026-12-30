module
public import Geometry.TowerPresentationSpaces
public import Geometry.FreeLocalExtension

@[expose] public section

/-! # The same obstruction test on the subpresheaf and colimit pairs -/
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

variable {G : Cell U → Prop}

/-- The geometric criteria include the relative square, continuous
lifts, the loop obstruction and the contractibility of the solution
space when a lift exists. -/
structure GeometricTests (G : Cell U → Prop) (Y : Pre (siteCat n)) (r : ℕ) : Prop where
  subobject : ∀ p, ¬ G p → Extension.LiftObstruction p Y r
  colimit : ∀ p, ¬ G p → LocalExtension.ObstructionOnPair p Y r

theorem upgrade (w : PresentationData G) (k : SegalFibrant (system n) Y)
    (f : 1 < r → n = 1) (t : Adjoin.Tests G Y r) : GeometricTests G Y r := by
  constructor
  · intro p h
    have a := Extension.upgrade (t p h).1 k (w.connected p h)
      (fun b => w.paths (f b) p h)
    exact Extension.upgrade_lifts (Extension.upgrade_continuous a k.injective) k
  exact fun p h => LocalExtension.upgrade (t p h).2 k

def OnTowers (R : Pre (siteCat 4)) : Prop :=
  (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)),
    GeometricTests E.generator (Presents.lower₁ R) 2) ∧
  (∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out),
    GeometricTests F.generator (Presents.lower₂ R) 1) ∧
  ∀ {O : Type} (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (G : Adjoin at₃ F.out), GeometricTests G.generator (Presents.lower₃ R) 0

theorem lemma_9_2 (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T) :
    OnTowers R := by
  obtain ⟨a,b,c⟩ := Adjoin.lemma_9_2 u k z
  exact ⟨fun E => upgrade E.edges_data (u.degree₁ k z).fibrant (fun _ => rfl) (a E),
    fun E F => upgrade (faces_data E F) (u.degree₂ k z).fibrant (by omega) (b E F),
    fun E F G => upgrade (solids_data E F G) (u.degree₃ k z).fibrant (by omega) (c E F G)⟩

end
end WeakUnits.Geometry.FreeTowers
