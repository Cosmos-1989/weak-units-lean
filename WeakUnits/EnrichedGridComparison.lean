module
public import WeakUnits.SimplicialPresheafNerve

@[expose] public section

/-! # Realizing the parameter direction of the classifying diagram -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open MG (Chain column read ordinary Ids)
open MG.Axis
open Ordinary (Relative RelFun)
open CutMaps.Nerve (ordinal)
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {K : Space.{1} 0} {Z : Space.{1} 1}

/-- The simplicial parameter is now the first coordinate. Its
diagonal with the last coordinate recovers the marked nerve. -/
def byDegree (M : Theta.Pre C → Prop) : Space.{1} 2 where
  pt p k := Grid (atDegree M p.1) (ordinal k) (ordinal p.2.1)
  res i s x := send (operator M i.1) (Rezk.pull (ordinalMap s) (ordinalMap i.2.1) x)
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def insert (M : Theta.Pre C → Prop) : Hom (MG.fixed (Rezk.nerve (diagrams M))) (byDegree M) where
  app {p _} x := send (Theta.Positive.Parameters.enter M (Pasting.simplex p.1)) x
  nat _ _ _ := rfl

theorem diagonal_insert (M : Theta.Pre C → Prop) : MG.faceMap ver (insert M) = liftNerve M := rfl

variable (P : Theory M)
include P

theorem layers (n : Nat) : Invertible (Rows.level (insert M) n) :=
  CSS.from_vertical (Theta.Positive.Parameters.nerve P n)

/-- All parameters here may be large. In particular the comparison
holds when the test diagram is a complete Segal space. -/
theorem lift_equiv (d : Fibrant Z) :
    Invertible (restrict (liftNerve M) Z) :=
  MG.diagonal_restrict (layers P) d

theorem comparison : Invertible (CSS.map (liftNerve M)) :=
  (CSS.complete_iff _).mpr fun d => lift_equiv P d.fibrant

end
end WeakUnits.Rezk.Kan.Enriched
