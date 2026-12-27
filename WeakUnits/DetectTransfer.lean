module
public import WeakUnits.DetectInFibre
public import WeakUnits.ClassifiedSuspension

@[expose] public section

/-! # Invariance of the relation on named cells under change of model -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {R : I → I → Prop} {n m : Nat}

variable {C : Cat} {S : Support C} {x z w : C.Obj} {X Y : Pre C}
    {r : GlobeFaces S z w} {e : Bool → (X.obj z).obj 0} {v : I → (X.obj w).obj 0}

theorem transfer_relation (pt : S.globe C.pt) (g : S.globe w) (f : Transform X Y)
    (k : InjectiveFibrant X) (l : InjectiveFibrant Y) (d : ∀ t, HEquiv (f.val t))
    (p : Agrees S X e) (c : detectPair R r X e v) :
    detectPair R r Y (fun i => (f.val z).app (e i)) (fun j => (f.val w).app (v j)) := by
  obtain ⟨b,a⟩ := boundary r p
  have h (i) : ((post S w f).app b).val _ (side r i) = (f.val z).app (e i) :=
    congrArg (f.val z).app (a i)
  apply (detectPair_iff r h).mpr
  exact ((detectPair_iff r a).mp c).send
    (Pasting.Over.equiv (f := f.val w) (g := post S w f) _ _
      (fun t => Site.Label.ext fun u _ => (f.natural u t).symm) rfl
      (evaluate_fib k _) (evaluate_fib l _) (space_kan k _) (space_kan l _)
      (d w) (post_equiv pt g f k l d)) (fun _ => rfl)

section Pure
variable (d : Disks.Pair n) {X : Pre (theta n)} {Z : Pre (siteCat n)}
    {e : Bool → (X.obj d.low).obj 0} {v : I → (X.obj d.high).obj 0}

open Augmented.Wall (probes change takePure)
open Strings Collapse Rect
open Fold (small large skin sides)
variable (u : Presents X Z)

theorem restrict_relation (k : InjectiveFibrant X) (p : Agrees (Support.thetaSystem n) X e)
    (c : detectPair R d.faces X e v) :
    detectPair R (sides d) Z (fun i => (u.compare.val (small d)).app (e i))
      (fun j => (u.compare.val (large d)).app (v j)) := by
  obtain ⟨b,a⟩ := boundary d.faces p
  have h (i) : ((changeRim d u).app b).val _ (side (sides d) i) =
      (u.compare.val (small d)).app (e i) :=
    (changeRim_side d u b i).trans (congrArg (u.compare.val (small d)).app (a i))
  apply (detectPair_iff (sides d) h).mpr
  exact ((detectPair_iff d.faces a).mp c).send
    (Pasting.Over.equiv (f := u.compare.val (large d)) (g := changeRim d u) _ _
      (Augmented.Wall.square (closed n) (Disks.point n) (pure_globe n) (high d) d.isHigh u.compare)
      rfl (evaluate_fib k _) (evaluate_fib u.fibrant _) (space_kan k _) (space_kan u.fibrant _)
      (u.equivalence (high d)) (Augmented.Wall.equiv (closed n) (Disks.point n) (pure_globe n)
        (high d) d.isHigh u.compare k u.fibrant u.equivalence)) (fun _ => rfl)
end Pure

section Suspension
open Strings Collapse.Wreath
open Outer (ob)
open Outer.Action (hom atPair)
variable {X Y : Pre (theta n)} {z w : (theta n).Obj}
variable {T : Pre (theta (n+1))} {a b : (ob (C := theta n) T).obj 0}
variable (d : Disks.Pair n) (e : Bool → ((hom T a b).obj d.low).obj 0)

theorem raise_relation {l : I → ((hom T a b).obj d.high).obj 0} (c : detectPair R d.faces (hom T a b) e l) :
    detectPair R (Disks.step d).faces T (fun i => (e i).val) (fun i => (l i).val) :=
  c.send (HEquiv.of_iso (suspended d e)) (fun _ => rfl)
end Suspension

end Classified

end
end WeakUnits.Theta.Indexed
