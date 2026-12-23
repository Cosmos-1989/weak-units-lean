module
public import WeakUnits.TamObjectPaths

@[expose] public section

/-! # Passing a comparison square to any prescribed tuple of objects -/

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

open Theta.Positive.Rect.Tuple (induced induced_equiv send)

def Square (c : Chart X U) (d : Chart Y V) (f : Hom X Y) (q : Transform U V) :=
  ∀ {p k} (x : X.pt p k), d.map.app (f.app x) = (q.val (idx p)).app (c.map.app x)

theorem Square.axis {c : Chart X U} {d : Chart Y V} {f : Hom X Y} {q : Transform U V}
    (s : Square c d f q) (p : Shape n) (w : HEquiv (q.val (idx p))) :
    HEquiv (onAxis f p) := by
  apply HEquiv.cancel_right (HEquiv.of_iso (d.simp p))
  have e : (onAxis f p).thenMap (d.simp p).to = (c.simp p).to.thenMap (q.val (idx p)) :=
    Map.ext (fun x => s x)
  rw [e]
  exact (HEquiv.of_iso (c.simp p)).comp w

variable {c : Chart A S} {d : Chart B T} {f : Hom A B} {q : Transform S T}

theorem Square.atObj (s : Square c d f q) (x : Obj A) :
    d.obj (f.app x) = (q.val (0,(grid n).pt)).app (c.obj x) :=
  (congrArg (object T) (s x)).trans (object_natural q _)

theorem Square.fibre (s : Square c d f q) (a : Tuple A m)
    (l : InjectiveFibrant S) (k : InjectiveFibrant T) (w : ∀ t, HEquiv (q.val t)) :
    ∃ r : Transform (EF S (c.list a)) (EF T (d.list (fun i => f.app (a i)))),
      (∀ t, HEquiv (r.val t)) ∧
        Square (c.cut a) (d.cut (fun i => f.app (a i))) (fibreNat f a) r := by
  have e : d.list (fun i => f.app (a i)) = send q (c.list a) := funext fun i => s.atObj (a i)
  have lift (b : Pts T m) (h : b = send q (c.list a)) :
      ∃ r : Transform (EF S (c.list a)) (EF T b), (∀ t, HEquiv (r.val t)) ∧
        ∀ t j (x : ((EF S (c.list a)).obj t).obj j),
          ((r.val t).app x).val = (q.val (m,t)).app x.val := by
    subst b
    exact ⟨induced q _,induced_equiv q l k w _,fun _ _ _ => rfl⟩
  obtain ⟨r,u,t⟩ := lift _ e
  exact ⟨r,u,fun x => Subtype.ext ((s x.val).trans (t _ _ ((c.cut a).map.app x)).symm)⟩

end
end WeakUnits.Tamsamani.Coordinates
