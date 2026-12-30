module
public import WeakUnits.TransportGeneratingGlobes

@[expose] public section

/-! # The three identifications preserve and reflect the original generating cells -/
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

theorem match_letters {W : Type} {T : Adjoin L P} (b : T.labels → W)
    (e : SetIso (L.hi.nerve Q) (L.hi.nerve T.out))
    (F : Sigma (Fibre b) → Cell (L.hi.nerve Q))
    (h : ∀ i, e.to.app (F ⟨b i,i,rfl⟩) = L.disk (T.attach.val i))
    (x : Cell (L.hi.nerve Q)) :
    (∃ i, F i = x) ↔ T.generator (e.to.app x) := by
  constructor
  · rintro ⟨⟨w,i,rfl⟩,rfl⟩
    exact ⟨i,(h i).symm⟩
  rintro ⟨i,r⟩
  refine ⟨⟨b i,i,rfl⟩,?_⟩
  exact (e.left _).symm.trans ((congrArg e.inv.app ((h i).trans r)).trans (e.left _))

theorem match_edges (x) :
    (letters₁ X.E).generated x ↔ X.generator ((X.pathIso.nerve at₁.hi).to.app x) :=
  match_letters (T := X) X.border (X.pathIso.nerve at₁.hi) (letters₁ X.E).letter
    (fun i => (at₁.onDisk X.pathIso.hom ((edges X.border).val i)).trans
      (congrArg at₁.disk (X.on_edges.2 i))) x

theorem match_faces (x) :
    (letters₂ (G X Y)).generated x ↔ Y.generator (((planeIso X Y).nerve at₂.hi).to.app x) :=
  match_letters (T := Y) (sides₂ X Y) ((planeIso X Y).nerve at₂.hi) (letters₂ (G X Y)).letter
    (fun i => (at₂.onDisk (planeIso X Y).hom ((faces (sides₂ X Y)).val i)).trans
      (congrArg at₂.disk ((on_faces X Y).2 i))) x

theorem match_solids (x) :
    (letters₃ (H X Y Z)).generated x ↔
      Z.generator (((volumeIso X Y Z).nerve at₃.hi).to.app x) :=
  match_letters (T := Z) (sides₃ X Y Z) ((volumeIso X Y Z).nerve at₃.hi)
    (letters₃ (H X Y Z)).letter
    (fun i => (at₃.onDisk (volumeIso X Y Z).hom ((solids (sides₃ X Y Z)).val i)).trans
      (congrArg at₃.disk ((on_solids X Y Z).2 i))) x

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
