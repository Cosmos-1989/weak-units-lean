module
public import WeakUnits.PathPullback

@[expose] public section

/-! # The two-dimensional substitution lemma with fixed endpoints and all old paths -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

variable (f : Site.NatMap P Q)

open Bar
open Pasting (Homotopic)
open Pasting.Fillers (Acyclic)
open Pasting.Arc (atEnd)
namespace Step
variable (A : Step p) (H : Step (f.app p))
    (c : ∀ q, A.old q → H.old (f.app q))
    {Y : Pre (siteCat n)} (k : Target 2 Y)
    (e : Fin 2 → (space (full H.larger) Y).obj 0) (g : (space H.smaller Y).obj 1)
    (h : ∀ j, (select Y (top H.smaller)).app (e j) = atEnd g j)
    {i : (Term.presentations p).Obj} (u : Obstruction.Connected (Term.presentations p).Hom i)
    {j : (Term.presentations (f.app p)).Obj}
    (w : Homotopic (induced (change f p)) (induced (Bar.fix (Term.presentations p) j)))

include h k u w

theorem substituted : Acyclic (A.paths ((transfer f A H c).endpoints e)
    ((transfer f A H c).oldPath g)) := by
  apply A.contractible_if_exists _ _ ((transfer f A H c).match_ends e g h) u k
  have r := pulled f A H c (Interval.problem e g h) k.fibrant w
  unfold problem at r
  rw [PairMap.pull_paths] at r
  exact r

omit h u in
theorem from_factors {I : (Term.presentations p).Obj}
    (v : Obstruction.Connected (Term.presentations p).Hom I) (s : ¬ Factor P p p)
    (t : ¬ Factor Q (f.app p) (f.app p))
    (ends : Fin 2 → (space (full (canonical _ t).larger) Y).obj 0)
    (path : (space (canonical _ t).smaller Y).obj 1)
    (eq : ∀ j, (select Y (top (canonical _ t).smaller)).app (ends j) = atEnd path j) :
    let a := canonical _ s
    let b := canonical _ t
    let m := transfer f a b (fun _ => factor_image f)
    Acyclic (a.paths (m.endpoints ends) (m.oldPath path)) :=
  substituted f _ _ (fun _ => factor_image f) k ends path eq v w

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
