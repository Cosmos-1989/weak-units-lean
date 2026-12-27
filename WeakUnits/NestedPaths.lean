module
public import WeakUnits.CancelPathRestriction

@[expose] public section

/-! # Path comparison over a larger prescribed domain -/

namespace WeakUnits.Theta.Site.PathRestriction
open Pasting (Simp Map TrivialFibration Contraction)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic terminate)
open Pasting.Fillers.FixedMaps (push)
open Indexed (Extensions endpoints)
variable {X Y : Simp} {C : Cat} {P : SetPre C} {T : Pre C} {A B D : Part P}

/-- In addition to an edge and a contraction, record the extension
property with varying paths as parameters and both ends fixed. -/
def Solves (p : Map X Y) (e : Fin 2 → X.obj 0) : Prop :=
  TrivialFibration (push (endpoints p e)) ∧
  ∀ g : Y.obj 1, (∀ j, p.app (e j) = atEnd g j) →
    (∃ q : X.obj 1, (∀ j, atEnd q j = e j) ∧ p.app q = g) ∧
    Acyclic (Extensions p e g) ∧ Nonempty (Contraction (terminate (Extensions p e g)))

theorem All.solves {p : Map X Y} {e : Fin 2 → X.obj 0} (a : All p e)
    (k : Pasting.KanFibration p) : Solves p e :=
  ⟨trivial_push _ _ k a,fun g h => ⟨Indexed.edge (Classical.choice (Acyclic.point (a g h))),
    a g h,Acyclic.contraction (a g h)⟩⟩

def OverCore (T : Pre C) (i : Below A B) (e : Fin 2 → (space (full P) T).obj 0) :=
  All (select T i) (fun j => (select T (top B)).app (e j))

/-- Extend *any* path on B to D, when both contain A and both satisfy
relative comparison over A, for the two specified maps of the full source. -/
theorem nested (k : InjectiveFibrant T) (i : Below A B) (j : Below B D)
    (e : Fin 2 → (space (full P) T).obj 0)
    (a : OverCore T i e) (b : OverCore T (i.trans j) e) :
    Solves (select T j) (fun v => (select T (top D)).app (e v)) := by
  apply All.solves _ (select_fib k j)
  exact cancel (select_fib k j) (select_fib k i) (select_fib k (i.trans j)) _ a b

end WeakUnits.Theta.Site.PathRestriction
