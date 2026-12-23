module
public import WeakUnits.FiltrationLifts
public import WeakUnits.StagePaths

@[expose] public section

/-! # Fixed endpoints and arbitrary prescribed initial paths through a filtration -/
namespace WeakUnits.Theta.Site

variable {C : Cat} {P X Y : SetPre C} {A B E : Part P} {W : Type} {I : Relative.Order W}

open Pasting.Arc (border across atEnd read read_end)
open Pasting.Fillers (Acyclic inc)

namespace PathRestriction
variable {M N : Pasting.Simp} (p : Pasting.Map M N) (e : Fin 2 → M.obj 0)

theorem recover (s : Pasting.PartialMap (Pasting.full (Pasting.simplex 1)) N) :
    across (read s) = s :=
  Pasting.PartialMap.ext fun t _ => (s.natural t (Pasting.Arrow.ident 1) trivial).symm

def All : Prop := ∀ g : N.obj 1, (∀ j, p.app (e j) = atEnd g j) →
  Acyclic (Indexed.Extensions p e g)

theorem fixed_data (h : All p e)
    (s : Pasting.PartialMap (Pasting.full (Pasting.simplex 1)) N)
    (u : (border e).post p = s.restr (inc _)) :
    Acyclic (Pasting.Fillers.space p (border e) s) := by
  have j : Acyclic (Indexed.Extensions p e (read s)) :=
    h (read s) (fun i => (read_end (u.symm.trans (Indexed.endpoints p e)) i).symm)
  unfold Indexed.Extensions at j
  rwa [recover] at j

theorem trivial_push (k : Pasting.KanFibration p) (h : All p e) :
    Pasting.TrivialFibration (Pasting.Fillers.FixedMaps.push (Indexed.endpoints p e)) := by
  intro K U V i
  exact Pasting.Fillers.FixedMaps.trivial_push (Indexed.endpoints p e) k
    (fun r g => fixed_data p e h _ ((Indexed.endpoints p e).trans g.symm)) i

end PathRestriction

namespace Filtration
open Pasting (PartialMap Simp Sub Map KanFibration)
open Pasting.Fillers (Acyclic inc wall)
variable {K L : Simp} {U : Sub K} {T : Pre C} (F : Filtration A B I)

theorem paths (k : InjectiveFibrant T) (e : Fin 2 → (space B T).obj 0)
    (h : ∀ w, PathRestriction.All (select T (F.attach w))
      (fun j => (select T (F.inside w)).app (e j))) :
    PathRestriction.All (select T F.initial) e := by
  intro g u
  refine F.relative k _ _ (Pasting.Arc.over _ _ _ u) ?_
  intro w s v
  rw [Indexed.endpoints] at v
  rw [Indexed.endpoints]
  apply PathRestriction.fixed_data _ _ (h w)
  rw [Indexed.endpoints]
  exact v

end Filtration

end WeakUnits.Theta.Site
