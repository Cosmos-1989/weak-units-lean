module
public import WeakUnits.SuspendedEvaluation

@[expose] public section

/-! # The source and target of every represented cell -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

def face : (n k : Nat) → Bool → (theta n).hom (disk n k) (disk n (k+1))
  | 0, _, _ => ()
  | n+1, 0, false => source (disk n 0)
  | n+1, 0, true => target (disk n 0)
  | n+1, k+1, b => up (face n k b)

theorem Reading.up_apply (R : Reading D x F) (S : Reading D y G)
    (u : (theta n).hom x y) (g : ∀ X, G.obj X → F.obj X)
    (e : ∀ {X} (a : V.Hom (D.shape y) X), R.read (V.mul (D.on u) a) = g X (S.read a))
    (A : Enriched V) (p : (D.tests.columns A).Panel (susp y)) :
    R.suspended.unpack A ((D.tests.columns A).nerve.res (up u) p) =
      (⟨(S.suspended.unpack A p).src,(S.suspended.unpack A p).dst,
        g _ (S.suspended.unpack A p).term⟩ : Slot F A) := by
  refine (congrArg (R.slot (A := A)) (at_up (D.tests.columns A) p u)).trans ?_
  exact congrArg (Slot.mk _ _) (e (arrowAt (D.tests.columns A) p).val)

theorem side_read (n k : Nat) (b : Bool) {A : (strict n).Obj}
    (f : (strict n).Hom (globe n (k+1)) A) :
    (globular n k).read ((strict n).mul ((description n).on (face n k b)) f) =
      side n k b A ((globular n (k+1)).read f) := by
  induction n generalizing k with
  | zero => exact congrArg ((globular 0 k).unpack A) ((description 0).read_pre _ f)
  | succ n ih =>
    refine (congrArg ((globular (n+1) k).unpack A) ((description (n+1)).read_pre _ f)).trans ?_
    cases k with
    | zero =>
      cases b
      · exact (globular n 0).suspended_source ((description (n+1)).read f)
      · exact (globular n 0).suspended_target ((description (n+1)).read f)
    | succ k =>
      exact (globular n k).up_apply (globular n (k+1)) (face n k b) (side n k b)
        (fun a => ih k a) A ((description (n+1)).read f)

theorem side_map (n k : Nat) (b : Bool) {A B : (strict n).Obj}
    (p : (strict n).Hom A B) (s : (cells n (k+1)).obj A) :
    side n k b B ((cells n (k+1)).map p s) = (cells n k).map p (side n k b A s) := by
  let f := (globular n (k+1)).name s
  have e : (globular n (k+1)).read f = s := (globular n (k+1)).read_name s
  rw [← e, ← Reading.post, ← side_read, ← side_read, ← (strict n).assoc, Reading.post]

end
end WeakUnits.StrictTower.Globes
