module
public import WeakUnits.ProjectPaths
public import WeakUnits.PathRetract

@[expose] public section

/-! # Relative natural paths between arbitrary subdiagrams -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp PartialMap KanFibration)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {L M : Source J C} {T : Target J C}

namespace Parts
variable {X : SetPre C} {Y : Pre C} {A B : Part X}

def through (i : Below A B) : Site.NatMap A.asPre B.asPre :=
  ⟨fun t => ⟨t.val,i t.val t.property⟩,fun _ _ => rfl⟩

theorem through_fibration (i : Below A B) (k : InjectiveFibrant Y) :
    KanFibration (along (through i) Y) := by
  intro K U V u d x y h
  obtain ⟨z,l,r⟩ := select_fib k i u d (x.post (partLabels B Y))
    (y.post (partLabels A Y)) (congrArg (fun t => Pasting.PartialMap.post t (partLabels A Y)) h)
  exact ⟨z.post (partMaps B Y),congrArg (fun t => Pasting.PartialMap.post t (partMaps B Y)) l,
    congrArg (fun t => Pasting.PartialMap.post t (partMaps A Y)) r⟩

theorem through_paths (i : Below A B) {e : Fin 2 → (labels B.asPre Y).obj 0}
    (h : PathRestriction.All (select Y i) (fun j => (partLabels B Y).app (e j))) :
    PathRestriction.All (along (through i) Y) e :=
  PathRestriction.of_retract (q := select Y i) (partLabels B Y) (partLabels A Y)
    (partMaps B Y) (partMaps A Y) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) e h

variable (d f : Parts M) (i : ∀ a, Below (d.part a) (f.part a))

def inclusionInto (i : ∀ a, Below (d.part a) (f.part a)) : SourceMap d.source f.source where
  val a := through (i a)
  natural _ _ := rfl

theorem between (s : T.Splitting) (k : ∀ a, InjectiveFibrant (T.obj a))
    (e : Fin 2 → (maps M T).obj 0)
    (test : ∀ {a b} (j : J.Hom a b),
      PathRestriction.All (select (T.obj a) (i b))
        (fun t => (select (T.obj a) (top (f.part b))).app
          ((allLabels _ _).app ((cross M T j).app (e t))))) :
    PathRestriction.Solves (project (d.inclusionInto f i) T)
      (fun t => (project f.inclusion T).app (e t)) := by
  apply PathRestriction.All.solves _ (project_fibration _ s
    (fun {a b} _ => through_fibration (i b) (k a)))
  apply project_paths _ s
  intro a b j
  apply through_paths (i b)
  exact test j

end Parts

end
end WeakUnits.Theta.Indexed
