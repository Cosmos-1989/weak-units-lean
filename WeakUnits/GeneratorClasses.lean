module
public import WeakUnits.GlobePathProduct
public import WeakUnits.GeneratorSquare

@[expose] public section

/-! # Realizing a change of generators from relative path classes -/
namespace WeakUnits.Theta.Site
open Pasting (Simp Map Sub PartialMap Arrow KanFibration)
variable {C : Cat} {P : SetPre C} {A B : Part P} {z : C.Obj} {U : Part (yo z)} {I : Type}
  {Y : Pre C} {m n k : Nat}

namespace Globes
variable (D : Globes A B U I)

open Pasting.Arc (atEnd Rel Joins Realizes)
open PathRestriction (point disregard)
variable {E : Part P} (i : Below B E) (e : Fin 2 → (space E Y).obj 0)

abbrev restricted (j : Fin 2) := (select Y i).app (e j)
abbrev fixed := (space A Y).constant ((select Y D.old).app (restricted i e 0)) 1
abbrev globalPaths := Indexed.Extensions (select Y (Below.trans D.old i)) e (fixed D i e)
abbrev changes := paths D (restricted i e) (fixed D i e)
abbrev atSlot := locals D (restricted i e) (fixed D i e)

def onGenerators : Map (globalPaths D i e) (changes D i e) :=
  PathRestriction.translate (p := select Y (Below.trans D.old i)) (q := select Y D.old)
    (select Y i) (Pasting.identity _) (fun _ => rfl) e (fixed D i e)

def values : Map (globalPaths D i e) (Pasting.Families.pi (atSlot D i e)) :=
  (onGenerators D i e).thenMap (split D _ _)

/-- The source of representatives can be a discrete family of equivalence
    cells. Their simultaneous extensions are compared only on components. -/
structure Representatives where
  letters : I → Type
  label : ∀ j, letters j → (atSlot D i e j).obj 0
  covers : ∀ j (s : (atSlot D i e j).obj 0), ∃ t,
    (atSlot D i e j).cls (label j t) = (atSlot D i e j).cls s
  extend : (∀ j, letters j) → (globalPaths D i e).obj 0
  generators : ∀ t j, (atSlot D i e j).cls ((values D i e).app (extend t) j) =
      (atSlot D i e j).cls (label j (t j))

variable {D i e}

theorem Representatives.onto (R : Representatives D i e) (k : InjectiveFibrant Y)
    (h : ∀ j, (select Y D.old).app (restricted i e j) = atEnd (fixed D i e) j)
    (w : (changes D i e).obj 0) :
    ∃ s, (changes D i e).cls ((onGenerators D i e).app s) = (changes D i e).cls w := by
  let t := fun j => (R.covers j ((split D _ _).app w j)).choose
  exact ⟨R.extend t,coordinates D _ _ h k (fun j => (R.generators t j).trans
    (R.covers j _).choose_spec)⟩

theorem Representatives.realizes (R : Representatives D i e) (k : InjectiveFibrant Y) :
    Realizes (select Y i) (select Y D.old) (e 0) (e 1) := by
  intro w x y s
  have ends (j) : atEnd w j = restricted i e j := by
    have f : j = 0 ∨ j = 1 := by omega
    rcases f with rfl|rfl
    · exact x
    exact y
  have over : (select Y D.old).app w = fixed D i e :=
    (s.atEnd 0).trans (congrArg (fun a => (space A Y).constant ((select Y D.old).app a) 1) x)
  have h (j) : (select Y D.old).app (restricted i e j) = atEnd (fixed D i e) j :=
    (congrArg (select Y D.old).app (ends j).symm).trans
      ((Pasting.Arc.natural _ _ _).trans (congrArg (fun u => atEnd u j) over))
  obtain ⟨t,d⟩ := R.onto k h (point w ends over)
  obtain ⟨r,m,f⟩ := PathRestriction.strict (select_fib k i) e w (fun j => (ends j).symm)
    ((disregard _ _ _).app t) (congrArg (disregard _ _ _).components d)
  exact ⟨r,m 0,m 1,f⟩

end Globes
end WeakUnits.Theta.Site
