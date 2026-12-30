module
public import WeakUnits.FreeDiagramShapes

@[expose] public section

/-! # The arrow tests on the actual projections of each free tower -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Ordinary Positive Positive.PureSite
open Positive.PureSite.Term (Cell Closed sections AtomicFamily)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.Diagram
open CellLevel Bundle Adjoin
open Site.PathRestriction (Solves)
noncomputable section
variable {n : Nat} {J : Category.{0,0}} {L : CellLevel n} {P : J.Obj → Four.{0}}
    {X : SetPre (siteCat n)} {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)}
    {U : Source J (siteCat n)} {Z : Source J (siteCat 4)}
    {R : Indexed.Target J (siteCat 4)}

variable {O : J.Obj → Type} (E : ∀ a, Adjoin at₁ (onObjectsOnly (O a)))
    (F : ∀ a, Adjoin at₂ (E a).out) (G : ∀ a, Adjoin at₃ (F a).out)

variable {B : Sides R} (i : Indexed.Injective R) (k : ∀ a, InjectiveFibrant (R.obj a))
    (cover : ∀ a, OnTowers (C := fun j => B.obj j a) (fun j => (B.labelled j).mark a))
include i k cover

theorem natural_edges {M : StrictAction (J := J) (fun a => (E a).out)}
    (d : Indexed.Span B M) (h : Preserves E M) :
    (edges E R M h).Natural (legEnds d) := by
  obtain ⟨s⟩ := Indexed.Target.splits i
  apply TestDiagram.combine _ _ s k
  intro a b f
  erw [funext (on_arrow d f)]
  exact tests (edges_atomic (E b)) (up₁ (E b) (R.obj a))
    ((cover a).1 (E b) (throughLeg d f))

theorem natural_faces {M : StrictAction (J := J) (fun a => (F a).out)}
    (d : Indexed.Span B M) (h : Preserves F M) :
    (faces E F R M h).Natural (legEnds d) := by
  obtain ⟨s⟩ := Indexed.Target.splits i
  apply TestDiagram.combine _ _ s k
  intro a b f
  erw [funext (on_arrow d f)]
  exact tests (faces_atomic (E b) (F b)) (up₂ (E b) (F b) (R.obj a))
    ((cover a).2.1 (E b) (F b) (throughLeg d f))

theorem natural_solids {M : StrictAction (J := J) (fun a => (G a).out)}
    (d : Indexed.Span B M) (h : Preserves G M) :
    (solids E F G R M h).Natural (legEnds d) := by
  obtain ⟨s⟩ := Indexed.Target.splits i
  apply TestDiagram.combine _ _ s k
  intro a b f
  erw [funext (on_arrow d f)]
  exact tests (solids_atomic (E b) (F b) (G b)) (up₃ (E b) (F b) (G b) (R.obj a))
    ((cover a).2.2 (E b) (F b) (G b) (throughLeg d f))

end
end WeakUnits.Theta.Indexed.Computads
