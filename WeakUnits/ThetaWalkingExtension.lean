module
public import WeakUnits.ThetaHorizontalGroupoid

@[expose] public section

/-! # Every inverse pair in a Segal object extends to the walking isomorphism -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (Theta.wreath (theta 0))}

open Theta.Support (thetaSystem)
open Theta.Positive.Outer (one dom arr ob tri dom_one)
open TupleFrame (enlarge leave)
open Pasting.Degeneracy (inject)

open Theta.Positive (site)
open Theta.Positive.Boundary (closed)
open Theta.Positive.Outer (Tri cod legMap Inverse CompleteSegal)
open Theta.Strings (leg)
open Pasting.Arc (Rel)

namespace Groupoid
open Theta.Positive.Unital.Mosaic.Flow (obj vertices)
open Theta.Positive.Unital.Mosaic.Flow.Travel (permitted objects_kan)
open Theta.Bisimplex (row)

def sample (z : (group S).obj n) : (S.obj (line n)).obj 0 :=
  z.val.val (x := line n) ((0 : Fin 1),Arrow.ident n) trivial

theorem natural (v : Arrow m n) (z : (group S).obj n) :
    sample ((group S).act v z) = (S.act (includeArrow (theta 0) v)).app (sample z) :=
  z.val.natural (includeArrow (theta 0) v) ((0 : Fin 1),Arrow.ident n) trivial

def diagonal (g : Map Bits.nerve (group S)) : Hom CSS.walking (read S) where
  app {p k} x := (S.obj (line p.1)).act (Arrow.drop k) (sample (g.app x))
  nat := by
    intro p q k l b s x
    have e := (congrArg (sample (S := S)) (g.natural (ordinal b.1) x)).trans
      (natural (ordinal b.1) (g.app x))
    let y := sample (S := S) (n := q.1) (g.app x)
    exact (congrArg ((S.obj (line p.1)).act (Arrow.drop k)) e).trans
      (((S.obj (line p.1)).comp (ordinal s) (Arrow.drop l) ((S.act (move b.1)).app y)).symm.trans
      (congrArg ((S.obj (line p.1)).act (ordinal s)) ((S.act (move b.1)).natural (Arrow.drop l) y).symm))

theorem follows (g : Map Bits.nerve (group S)) :
    (diagonal g).app (p := MG.edge) (k := 0) id = sample (g.app (m := 1) id) := by
  change (arr S).act (Arrow.drop 0) _ = _
  have e : Arrow.drop 0 = Arrow.ident 0 := Arrow.ext fun _ h => (Nat.eq_zero_of_le_zero h).symm
  rw [e]
  exact (arr S).ident _

theorem coherent (d : Theta.SegalFibrant support S) {x : (arr S).obj 0}
    (h : InverseEdge S x) : MG.Universal.Coherent (high S) ⟨x⟩ := by
  obtain ⟨g,r⟩ := Bits.extend (kan d) (select h)
  exact ⟨(diagonal g).comp (TupleFrame.enter _),
    congrArg ULift.up ((follows g).trans ((congrArg sample r).trans (S.ident x)))⟩

end Groupoid

end Line

end
end WeakUnits.Rezk.Kan.Basis
