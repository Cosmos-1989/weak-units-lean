module
public import WeakUnits.PreserveFreeBoundaries

@[expose] public section

/-! # Diagrams of intrinsic closed families extended by the empty set to dimension four -/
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

variable (R : Indexed.Target J (siteCat 4))

def edges (M : StrictAction (J := J) (fun a => (E a).out)) (h : Preserves E M) :=
  testDiagram E M (fun a => (E a).edges_atomic) h
    (((stepUp₁ R M (fun a => (E a).edge_void₂)).seq
      (stepUp₂ R M (fun a => (E a).edge_void₃))).seq
        (stepUp₃ R M (fun a => (E a).edge_void₄)))

def faces (M : StrictAction (J := J) (fun a => (F a).out)) (h : Preserves F M) :=
  testDiagram F M (fun a => faces_atomic (E a) (F a)) h
    ((stepUp₂ R M (fun a => face_void₃ (E a) (F a))).seq
      (stepUp₃ R M (fun a => face_void₄ (E a) (F a))))

def solids (M : StrictAction (J := J) (fun a => (G a).out)) (h : Preserves G M) :=
  testDiagram G M (fun a => solids_atomic (E a) (F a) (G a)) h
    (stepUp₃ R M (fun a => solid_void₄ (E a) (F a) (G a)))

end
end WeakUnits.Theta.Indexed.Computads
