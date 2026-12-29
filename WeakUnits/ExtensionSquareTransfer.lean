module
public import WeakUnits.PathFibreTransport

@[expose] public section

/-! # Transfer of every prescribed path and all higher parameter fillers -/

namespace WeakUnits.Theta.Indexed.PathSquare
open Pasting Pasting.Arc
noncomputable section
variable {X Y U V : Simp} {p : Map X Y} {q : Map U V}
    {e : Fin 2 → X.obj 0} {l : Fin 2 → U.obj 0} {g : Y.obj 1} {d : V.obj 1}

open Site.PathRestriction

theorem transfer (i : SimpIso X U) (j : SimpIso Y V)
    (h : p.thenMap j.to = i.to.thenMap q) (w : ∀ b, i.to.app (e b) = l b)
    (s : All p e) : All q l := by
  intro d t L W
  let g := j.inv.app d
  have k : j.to.app g = d := j.right d
  have a (b) : p.app (e b) = atEnd g b := by
    apply j.one
    have m := congrArg (fun v : Map X V => v.app (e b)) h
    refine m.trans ((congrArg q.app (w b)).trans ((t b).trans ?_))
    exact (congrArg (fun z : V.obj 1 => atEnd z b) k.symm).trans (j.to.natural _ _).symm
  let m := iso i j h w k
  exact Fillers.Acyclic.retract (s g a) m.inv m.to (fun _ => m.right _) W

theorem solve (i : SimpIso X U) (j : SimpIso Y V)
    (h : p.thenMap j.to = i.to.thenMap q) (w : ∀ b, i.to.app (e b) = l b)
    (s : Solves p e) (f : KanFibration q) : Solves q l :=
  All.solves (transfer i j h w (of_trivial_push e s.1)) f

end
end WeakUnits.Theta.Indexed.PathSquare
