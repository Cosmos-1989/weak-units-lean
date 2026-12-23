module
public import WeakUnits.TamSentTuple

@[expose] public section

/-! # Discretization preserves and reflects equivalences between complete n-fold models -/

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

open Recursive.Essential (FibreDK Input Diagram detect_T comparison_span)
open Theta.Positive.Rect.Multi (truncated truncated_iff)
open Ordinary (RelFun)

open Recursive.Essential (pull label cl_eq represented reflected globular mul_restrict
  d02 d13 d012 d123 identity multiply hit_three isomorphic)
open Theta.Positive.Rect.Prolong.Full (AxisComplete identityAt side)
open Theta.Positive.Rect.Prolong.Full renaming axis → level
variable {x y : Obj A}

open Theta.Positive.Rect.Multi (Onto OnHoms recognize)
open Pasting (Truncated)
variable {c : Chart X U} {d : Chart Y V} {f : Hom X Y} {q : Transform U V}

theorem Square.reflect (s : Square c d f q)
    (k : Fold n U) (l : Fold n V) (a : TopHoms U) (b : TopHoms V) (e : FibreDK f) :
    ∀ t, HEquiv (q.val t) := by
  induction n with
  | zero => exact fun _ => s.reflect_axis (zero _) a b e.1 e.2
  | succ n ih =>
    apply recognize q k l (s.onto l e)
    intro z t
    obtain ⟨r,u⟩ := Classical.skolem.mp (fun i => c.obj_onto (z i))
    have w : c.list (m := 1) r = z := funext u
    subst z
    exact (pushed_iff _ _ _ _ t).mp
      (ih (s.onCut r) (k.onTuple _) (l.onTuple _) (a.onTuple k _) (b.onTuple l _) (e.2 r) t)

theorem discrete_criterion (p : Transform U V)
    (k : Fold n U) (l : Fold n V) (a : TopHoms U) (b : TopHoms V) :
    Recursive.Essential.DK (mapD (readMap p)) ↔ ∀ t, HEquiv (p.val t) :=
  (Recursive.Essential.detect _).symm.trans
    ⟨Square.reflect (c := standard U) (d := standard V) (q := p) (fun _ => rfl) k l a b,
      map_dk p k.injective l.injective⟩

theorem reflects {A B : (truncated n).target.Obj}
    (p : (truncated n).target.Hom A B) :
    (Recursive.Essential.sets.{0} n).weak ((discretize n).map p) ↔
      (truncated n).target.weak p :=
  discrete_criterion p A.property.1 B.property.1
    ((truncated_iff _).mp A.property).2 ((truncated_iff _).mp B.property).2

end
end WeakUnits.Tamsamani.Coordinates
