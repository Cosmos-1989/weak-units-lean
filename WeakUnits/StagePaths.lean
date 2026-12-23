module
public import WeakUnits.StageObstruction
public import WeakUnits.NaturalPaths

@[expose] public section

/-! # The principal value of the path problem with both endpoints fixed -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

open Pasting.Arc (atEnd border across)
open Pasting.Fillers (Acyclic)
namespace Interval
variable (e : Fin 2 → (space (full P) T).obj 0) (g : (space B T).obj 1)
  (h : ∀ j, (select T (top B)).app (e j) = atEnd g j)

def problem : Problem B T Pasting.Track.ends :=
  ⟨border e,across g,Pasting.Arc.over _ _ _ h⟩

theorem solutions : (problem e g h).solutions =
    Indexed.Extensions (select T (top B)) e g := rfl

def ends (s : P.obj x) (j : Fin 2) : (T.obj x).obj 0 := (e j).val s trivial

def edge (s : P.obj x) : (space (cut B s) T).obj 1 where
  val _ r := g.val _ r
  natural f u r := (g.congr _ (B.stable f r) (P.comp f u s).symm).trans (g.natural f _ r)

include h in
theorem sides (s : P.obj x) (j : Fin 2) :
    (evaluate T (cut B s)).app (ends e s j) = atEnd (edge g s) j :=
  Label.ext fun f r => ((e j).natural f s trivial).symm.trans (Label.at_eq (h j) _ r)

theorem start (s : P.obj x) : (problem e g h).start s = border (ends e s) := by
  apply PartialMap.ext
  rintro n t (rfl|rfl) <;> rfl

theorem rim (s : P.obj x) : (problem e g h).rim s = across (edge g s) := rfl

theorem local_path (s : P.obj x) : (problem e g h).atSection s =
    Indexed.Extensions (evaluate T (cut B s)) (ends e s) (edge g s) := by
  unfold Problem.atSection
  rw [start,rim]

theorem read (u : Nonempty ((problem e g h).solutions.obj 0)) :
    ∃ t, (∀ j, atEnd t j = e j) ∧ (select T (top B)).app t = g :=
  Indexed.edge (Classical.choice u)

theorem from_edge {X Y : Simp} {p : Map X Y} {e : Fin 2 → X.obj 0} {g : Y.obj 1}
    {t : X.obj 1} (u : ∀ j, atEnd t j = e j) (v : p.app t = g) :
    Nonempty ((Indexed.Extensions p e g).obj 0) := by
  have m := Pasting.Arc.over (Pasting.identity X) e t (fun j => (u j).symm)
  have l := (Indexed.image p t).trans (congrArg (@across Y) v)
  exact ⟨⟨⟨fun w => (across t).val w.1 trivial,
    fun f w => (across t).natural f w.1 trivial⟩,
    fun a _ => ⟨fun b => (Pasting.val_eq m a b).symm,Pasting.val_eq l a trivial⟩⟩⟩

theorem edge_iff :
    (∃ t, (∀ j, atEnd t j = e j) ∧ (select T (top B)).app t = g) ↔
      Nonempty ((problem e g h).solutions.obj 0) :=
  ⟨fun ⟨_,u,v⟩ => from_edge u v,read e g h⟩

end Interval

end WeakUnits.Theta.Attachment
