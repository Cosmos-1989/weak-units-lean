module
public import WeakUnits.ChosenProjection
public import WeakUnits.ChosenPrism
public import WeakUnits.EnrichedMarkedExtension

@[expose] public section

/-! # The projection covers all DK arrows and reflects the marked mapping subspace -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

variable (R : Choice n) {Z : Tamsamani.Space.{1} 1}

def dk (x : (strings R).pt MG.edge 0) := MG.marks (source n) ((forgetAll R).app x)

theorem reflects (x : (strings R).pt MG.edge 0) :
    Enriched.equivalences (truncated n).contains ((value R).app x) ↔ dk R x :=
  reflects_weak n 0 (a := (includeAll R 0).obj (x.point 0))
    (b := (includeAll R 0).obj (x.point 1)) (x.arrow (show (0 : Fin 2) ≤ 1 by decide))

theorem covers (x : (MG.ordinary (source n)).pt MG.edge 0) (e : MG.marks (source n) x) :
    ∃ y : (strings R).pt MG.edge 0, dk R y ∧ (forgetAll R).app y = x := by
  let y := lift R 0 (m := 1) x
  have h : (forgetAll R).app (p := MG.edge) (k := 0) y = x := drop_lift R 0 x
  exact ⟨y,(congrArg (MG.marks (source n)) h).mpr e,h⟩

theorem inverts (x : (strings R).pt MG.edge 0) (e : dk R x) :
    MG.Weak (Rezk.nerve (source n)) ((projection R).app x) :=
  MG.image (identities n) e

theorem selected {p : Shape 0} {k : Nat}
    (x : (MapSpace (MG.ordinary (source n)) Z).pt p k) :
    (MG.selected (MG.marks (source n)) Z).has x ↔
      (MG.selected (dk R) Z).has ((Rezk.Kan.restrict (forgetAll R) Z).app x) := by
  constructor
  · exact fun h y e i => h _ e i
  intro h y e
  obtain ⟨u,w,rfl⟩ := covers R y e
  exact h u w

def pull (Z : Tamsamani.Space.{1} 1) :
    Tamsamani.Hom (MG.inverting (source n) Z) (MG.functors (dk R) Z) :=
  cut (Rezk.Kan.restrict (forgetAll R) Z) (fun x => (selected R x).mp)

theorem marked_mapping (h : Fibrant Z) : Invertible (pull R Z) :=
  (mapping R h).restrict (MG.selected_closed _ _) (MG.selected_closed _ _)
    (fun x => selected R x)

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
