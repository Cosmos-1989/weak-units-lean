module
public import WeakUnits.RealizationLiftSpace

@[expose] public section

/-! # Two-sided naturality of the comparison projection -/

namespace WeakUnits.Theta.Positive.Realization
open Site Disks
open Pasting (Map Simp)
open Pasting.Arc (fibre)
noncomputable section

variable {n : Nat} {X Y : Pre (theta n)} {P Q : Space (site n)}
  {A : Marking (globes n) P} {B : Marking (globes n) Q}

theorem project_pre (a : Marking.Hom A B) (X : Pre (theta n)) :
    ((send a).into X).thenMap (project A X) = (project B X).thenMap (a.pre X) := by
  apply Map.ext
  intro m t
  apply Subtype.ext
  exact congrArg (fun r : Mor P (restrict (site n) (realize B)) =>
    (r.into (restrict (site n) X)).app ((restriction (site n) (realize B) X).app t))
      (natural a)

theorem project_post (A : Marking (globes n) P) (b : Transform X Y) :
    (b.out (realize A)).thenMap (project A Y) = (project A X).thenMap (A.post b) := rfl

section
variable {K L M N : Simp} {p : Map K L} {q : Map M N} {s : L.obj 0} {t : N.obj 0}

def onFibre (u : Map K M) (v : Map L N) (r : u.thenMap q = p.thenMap v)
    (e : v.app s = t) : Map (fibre p s).toSimp (fibre q t).toSimp where
  app {m} a := ⟨u.app a.val,by
    have h : q.app (u.app a.val) = v.app (p.app a.val) :=
      congrArg (fun f : Map K N => f.app a.val) r
    exact h.trans ((congrArg v.app a.property).trans
      ((v.natural (Pasting.Arrow.drop m) s).trans (congrArg (fun z => N.constant z m) e)))⟩
  natural g a := Subtype.ext (u.natural g a.val)
end

end
end WeakUnits.Theta.Positive.Realization
