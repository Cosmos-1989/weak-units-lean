module
public import WeakUnits.TamChartSquare

@[expose] public section

/-! # Objectwise equivalences of injective diagrams pass every recursive hom test -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj Cell Eqv Step Related pair face eqv_map)
open Theta.Positive.Rect.Tuple (walk connected)
open Theta.Positive.Rect.Multi (Fold TopHoms)

open Recursive.Essential (FibreDK)

theorem Square.dk {c : Chart X U} {d : Chart Y V} {f : Hom X Y} {q : Transform U V}
    (s : Square c d f q) (l : InjectiveFibrant U) (k : InjectiveFibrant V)
    (w : ∀ t, HEquiv (q.val t)) : FibreDK f := by
  induction n with
  | zero => exact components f (s.axis (zero _) (w _))
  | succ n ih =>
    constructor
    · intro y
      obtain ⟨z,b⟩ := (w (0,(grid n).pt)).onto (d.obj y)
      obtain ⟨x,h⟩ := c.obj_onto z
      subst z
      exact ⟨x,d.related k ((congrArg _ (s.atObj x)).trans b)⟩
    · intro a
      obtain ⟨r,u,t⟩ := s.fibre a l k w
      exact ih t (Theta.Positive.Rect.Tuple.injective l _)
        (Theta.Positive.Rect.Tuple.injective k _) u

theorem Chart.fibreCondition (c : Chart X U) (k : Fold n U) (t : TopHoms U) :
    FibreCondition X := by
  induction n with
  | zero =>
    intro p
    exact fills ((c.simp p).truncated t)
  | succ n ih =>
    intro m a
    exact ih (c.cut a) (k.onTuple _) (t.onTuple k _)

theorem map_dk (p : Transform U V) (k : InjectiveFibrant U) (l : InjectiveFibrant V)
    (w : ∀ t, HEquiv (p.val t)) : FibreDK (readMap p) :=
  Square.dk (c := standard U) (d := standard V) (q := p) (fun _ => rfl) k l w

end
end WeakUnits.Tamsamani.Coordinates
