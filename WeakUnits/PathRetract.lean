module
public import WeakUnits.FiltrationPaths
public import WeakUnits.AcyclicFibres

@[expose] public section

/-! # Path comparisons under retracts of restriction maps -/

namespace WeakUnits.Theta.Site.PathRestriction
open Pasting (Simp Map val_eq)
open Indexed (Extensions endpoints image)
variable {X Y U V : Simp} {p : Map X Y} {q : Map U V}

/-- A commuting square gives a simplicial map on spaces of paths
with both endpoints and the entire projected path fixed. -/
def pushSquare (i : Map X U) (j : Map Y V)
    (sq : ∀ {n} (x : X.obj n), q.app (i.app x) = j.app (p.app x))
    {e : Fin 2 → X.obj 0} {g : Y.obj 1} {e' : Fin 2 → U.obj 0} {g' : V.obj 1}
    (h : (fun a => i.app (e a)) = e') (k : j.app g = g') :
    Map (Extensions p e g) (Extensions q e' g') where
  app s := ⟨s.val.thenMap i,fun t v =>
    ⟨fun d => (congrArg i.app ((s.property t v).1 d)).trans
      (val_eq ((endpoints i e).trans (congrArg Pasting.Arc.border h)) t d),
    (sq _).trans ((congrArg j.app (s.property t v).2).trans
      (val_eq ((image j g).trans (congrArg Pasting.Arc.across k)) t trivial))⟩⟩
  natural _ _ := rfl

/-- A retract of a path comparison, preserving restriction, still
solves all relative lifting problems in all parameter dimensions. -/
theorem of_retract (i : Map X U) (j : Map Y V) (r : Map U X) (s : Map V Y)
    (sq : ∀ {n} (x : X.obj n), q.app (i.app x) = j.app (p.app x))
    (sq' : ∀ {n} (x : U.obj n), p.app (r.app x) = s.app (q.app x))
    (l : ∀ {n} (x : X.obj n), r.app (i.app x) = x)
    (m : ∀ {n} (y : Y.obj n), s.app (j.app y) = y)
    (e : Fin 2 → X.obj 0) (a : All q (fun b => i.app (e b))) : All p e := by
  intro g h
  have b : Pasting.Fillers.Acyclic (Extensions q (fun v => i.app (e v)) (j.app g)) :=
    a (j.app g) (fun v => (sq _).trans
      ((congrArg j.app (h v)).trans (j.natural _ g)))
  intro L W
  refine b.retract (pushSquare i j (p := p) (q := q) sq rfl rfl)
    (pushSquare r s (p := q) (q := p) sq' (funext fun v => l (e v)) (m g)) ?_ W
  exact fun x => Subtype.ext (Map.ext fun _ => l _)

end WeakUnits.Theta.Site.PathRestriction
