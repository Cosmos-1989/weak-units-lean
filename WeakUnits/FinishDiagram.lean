module
public import WeakUnits.BetweenParts

@[expose] public section

/-! # Parametric extension from a stable family to the entire diagram -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp PartialMap KanFibration)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {L M : Source J C} {T : Target J C}

theorem _root_.WeakUnits.Theta.Site.PathRestriction.Solves.all {X Y : Simp}
    {p : Map X Y} {e : Fin 2 → X.obj 0} (s : PathRestriction.Solves p e) :
    PathRestriction.All p e := fun g h => (s.2 g h).2.1

namespace Parts
variable {X : SetPre C} {Y : Pre C} {A : Part X}

theorem inclusion_fibration (A : Part X) (k : InjectiveFibrant Y) :
    KanFibration (along A.embed Y) := by
  intro K U V u d x y h
  obtain ⟨z,l,r⟩ := select_fib k (top A) u d (x.post (allLabels X Y))
    (y.post (partLabels A Y)) (congrArg (fun t => PartialMap.post t (partLabels A Y)) h)
  exact ⟨z.post (asMaps X Y),congrArg (fun t => PartialMap.post t (asMaps X Y)) l,
    congrArg (fun t => PartialMap.post t (partMaps A Y)) r⟩

theorem finish (d : Parts M) (s : T.Splitting) (k : ∀ a, InjectiveFibrant (T.obj a))
    (e : Fin 2 → (maps M T).obj 0)
    (test : ∀ {a b} (j : J.Hom a b),
      PathRestriction.All (select (T.obj a) (top (d.part b)))
        (fun t => (allLabels _ _).app ((cross M T j).app (e t)))) :
    PathRestriction.Solves (project d.inclusion T) e := by
  apply PathRestriction.All.solves _ (project_fibration _ s
    (fun {a b} _ => inclusion_fibration (d.part b) (k a)))
  exact project_paths _ s e (fun j => from_labels (test j))

end Parts

end
end WeakUnits.Theta.Indexed
