module
public import WeakUnits.GlobularProducts
public import WeakUnits.StrictPlaneTriangles

@[expose] public section

/-! # The binary diagram and its two matching i-faces -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {n k i : Nat} {K L : SetPre (theta n)}

def endpoint : ∀ (n k i : Nat), i < k → Bool → (theta n).hom (disk n i) (disk n k)
  | 0, _, _, _, _ => ()
  | n+1, k+1, 0, _, false => source (disk n k)
  | n+1, k+1, 0, _, true => target (disk n k)
  | n+1, k+1, i+1, h, e => up (endpoint n k i (Nat.lt_of_succ_lt_succ h) e)

theorem read_endpoint (h : i < k) (e : Bool) {A : (strict n).Obj}
    (f : (strict n).Hom (globe n k) A) :
    (globular n i).read ((strict n).mul ((description n).on (endpoint n k i h e)) f) =
      endAt n k i h e A ((globular n k).read f) := by
  induction n generalizing k i with
  | zero => exact congrArg ((globular 0 i).unpack A) ((description 0).read_pre _ f)
  | succ n ih =>
    refine (congrArg ((globular (n+1) i).unpack A) ((description (n+1)).read_pre _ f)).trans ?_
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero =>
        cases e
        · exact (globular n k).suspended_source ((description (n+1)).read f)
        · exact (globular n k).suspended_target ((description (n+1)).read f)
      | succ i =>
        have g := Nat.lt_of_succ_lt_succ h
        exact (globular n i).up_apply (globular n k) (endpoint n k i g e)
          (endAt n k i g e) (fun a => ih g a) A ((description (n+1)).read f)

/-- A single two-column witness under i suspensions. -/
def Joins : ∀ (n k _i : Nat) (K : SetPre (theta n)),
    K.obj (disk n k) → K.obj (disk n k) → K.obj (disk n k) → Prop
  | 0, _, _, _, _, _, _ => False
  | _+1, 0, _, _, _, _, _ => False
  | n+1, k+1, 0, K, a, b, c => Triangle (C := theta n) K (disk n k) a b c
  | n+1, k+1, i+1, K, a, b, c => Joins n k i (homs (C := theta n) K) a b c

namespace Joins
variable {a b c d : K.obj (disk n k)}

theorem map (u : Joins n k i K a b c) (v : NatMap K L) :
    Joins n k i L (v.app a) (v.app b) (v.app c) := by
  induction n generalizing k i with
  | zero => exact False.elim u
  | succ n ih =>
    cases k with
    | zero => exact False.elim u
    | succ k =>
      cases i with
      | zero => exact Triangle.map (C := theta n) (x := disk n k) u v
      | succ i => exact ih (k := k) (i := i) (K := homs K) (L := homs L) u (v.pull (suspension (theta n)))

theorem meet (h : i < k) (u : Joins n k i K a b c) :
    K.res (endpoint n k i h true) a = K.res (endpoint n k i h false) b := by
  induction n generalizing k i with
  | zero => exact False.elim u
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => exact Planes.triangle_meets (C := theta n) (x := disk n k) (K := K) u
      | succ i => exact ih (K := homs (C := theta n) K) (Nat.lt_of_succ_lt_succ h) u

theorem unique (u : Joins n k i K a b c) (v : Joins n k i K a b d)
    (s : StrictSegal (Support.thetaSystem n) K) : c = d := by
  induction n generalizing k i with
  | zero => exact False.elim u
  | succ n ih =>
    cases k with
    | zero => exact False.elim u
    | succ k =>
      cases i with
      | zero =>
        exact Triangle.unique (x := disk n k) (C := theta n) u v
          (spine (S := Support.thetaSystem n) s)
      | succ i =>
        exact ih (k := k) (i := i) (K := homs (C := theta n) K) u v
          (hom_strict (theta_constant n) s)

end Joins

end
end WeakUnits.StrictTower.Globes
