module
public import WeakUnits.RelativeComparison

@[expose] public section

/-! # From a subpresheaf of a diagram to natural relative paths -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}

def allLabels (X : SetPre C) (Y : Pre C) : Map (labels X Y) (space (full X) Y) :=
  ⟨fun p => p.label,fun _ _ => rfl⟩

def asMaps (X : SetPre C) (Y : Pre C) : Map (space (full X) Y) (labels X Y) :=
  ⟨fun p => ⟨fun s => p.val s trivial,fun f s => p.natural f s trivial⟩,fun _ _ => rfl⟩

def partLabels (A : Part X) (Y : Pre C) : Map (labels A.asPre Y) (space A Y) :=
  ⟨fun p => p.onPart,fun _ _ => rfl⟩

def partMaps (A : Part X) (Y : Pre C) : Map (space A Y) (labels A.asPre Y) :=
  ⟨fun p => p.map,fun _ _ => rfl⟩

theorem from_labels {e : Fin 2 → (labels X Y).obj 0}
    (h : PathRestriction.All (select Y (top A)) (fun j => (allLabels X Y).app (e j))) :
    PathRestriction.All (along A.embed Y) e := by
  intro g t L W
  have u (j) : (select Y (top A)).app ((allLabels X Y).app (e j)) =
      atEnd ((partLabels A Y).app g) j := congrArg (partLabels A Y).app (t j)
  exact Pasting.Fillers.Acyclic.retract (h _ u)
    (PathRestriction.translate (allLabels X Y) (partLabels A Y) (fun _ => rfl) e g)
    (PathRestriction.translate (q := along A.embed Y) (asMaps X Y) (partMaps A Y) (fun _ => rfl)
      (fun j => (allLabels X Y).app (e j)) ((partLabels A Y).app g)) (fun _ => rfl) W

/-- Generator-preserving transition maps are needed only on the indicated
    subpresheaves. The index category acts contravariantly. -/
structure Parts (M : Source J C) where
  part : ∀ a, Part (M.obj a)
  stable : ∀ {a b x} (i : J.Hom a b) {s : (M.obj b).obj x}, (part b).has s →
    (part a).has ((M.res i).app s)

namespace Parts
variable (d : Parts M)

def source : Source J C where
  obj a := (d.part a).asPre
  res i := ⟨fun s => ⟨(M.res i).app s.val,d.stable i s.property⟩,
    fun f s => Subtype.ext ((M.res i).natural f s.val)⟩
  one s := Subtype.ext (M.one s.val)
  mul i j s := Subtype.ext (M.mul i j s.val)

def inclusion : SourceMap d.source M where
  val a := (d.part a).embed
  natural _ _ := rfl

theorem extend_split (e : Fin 2 → (maps M T).obj 0) (g : (maps d.source T).obj 1) (h : T.Splitting)
    (ends : ∀ j, (project d.inclusion T).app (e j) = atEnd g j)
    (test : ∀ {a b} (f : J.Hom a b),
      PathRestriction.All (select (T.obj a) (top (d.part b)))
        (fun j => (allLabels _ _).app ((cross M T f).app (e j)))) :
    (∃ q : (maps M T).obj 1, (∀ j, atEnd q j = e j) ∧ (project d.inclusion T).app q = g) ∧
    Nonempty (Pasting.Contraction (terminate (Extensions (project d.inclusion T) e g))) := by
  apply natural_paths_split d.inclusion e g h ends
  intro a b f
  apply from_labels (e := fun j => (cross M T f).app (e j)) (test f)
  intro j
  exact (congrArg (cross d.source T f).app (ends j)).trans ((cross d.source T f).natural _ g)

theorem extend (e : Fin 2 → (maps M T).obj 0) (g : (maps d.source T).obj 1) (h : Injective T)
    (ends : ∀ j, (project d.inclusion T).app (e j) = atEnd g j)
    (test : ∀ {a b} (f : J.Hom a b),
      PathRestriction.All (select (T.obj a) (top (d.part b)))
        (fun j => (allLabels _ _).app ((cross M T f).app (e j)))) :
    (∃ q : (maps M T).obj 1, (∀ j, atEnd q j = e j) ∧ (project d.inclusion T).app q = g) ∧
    Nonempty (Pasting.Contraction (terminate (Extensions (project d.inclusion T) e g))) := by
  exact d.extend_split e g (Classical.choice (Target.splits h)) ends test

end Parts
end
end WeakUnits.Theta.Indexed
