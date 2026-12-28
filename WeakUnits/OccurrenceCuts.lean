module
public import WeakUnits.OccurrenceRelabelling
public import WeakUnits.ProductNameUniqueness

@[expose] public section

/-! # The event bijection from simultaneous cuts is the substitution bijection of Lemma 3.3 -/

namespace WeakUnits.Rewriting.Marked
open Cutting Words
variable {P : Rules} {Z : Three P} {a b : Cell3 Z} {d : Axis}
noncomputable section
namespace Register

abbrev Event (a : Cell3 Z) := (spaceBook Z).E a
abbrev history (a : Cell3 Z) : Script Z (Event a) := (exists_script a).choose_spec.choose
theorem represents (a : Cell3 Z) : Realizes (history a) a :=
  (exists_script a).choose_spec.choose_spec

def display (a : Cell3 Z) : Assembly Z := ⟨a,Event a,history a,represents a⟩

abbrev order (a : Cell3 Z) := (spaceBook Z).R a
abbrev Pair (a : Cell3 Z) := (spaceBook Z).Pair a

def combined (e : d.Fits a.src b.src) : Assembly Z :=
  Assembly.join d (display a) (display b) e

theorem occurrence_iff (e : d.Fits a.src b.src)
    {f : Event a ⊕ Event b → Event (d.lower a b)} :
    Assembly.Change (combined e) (display (d.lower a b)) f ↔
      Relabels ((represents a).product (represents b) e).events
        ((spaceBook Z).D (d.lower a b)) f := by
  apply Iff.trans _ (same_occurrences ((represents a).product (represents b) e)
    (represents (d.lower a b)))
  exact ⟨fun v => v.sound.2,Assembly.Change.complete (x := combined e) (y := display (d.lower a b)) rfl⟩

theorem pairing_of_change (e : d.Fits a.src b.src)
    {f : Event a ⊕ Event b → Event (d.lower a b)}
    (m : Assembly.Change (combined e) (display (d.lower a b)) f) :
    ∃ P : (spaceBook Z).Pairing d.lower a b, P.name = f := by
  have u : Relabels ((represents a).product (represents b) e).events
      ((spaceBook Z).D (d.lower a b)) f := (occurrence_iff e).mp m
  obtain ⟨g,_,_,z⟩ := u.inverse
  have paired (i : Pair a) (j : Pair b) :=
    (represents a).paired (represents b) e i.split j.split
  let s := fun i j => (paired i j).1
  refine ⟨⟨f,fun i => ⟨g i,z i⟩,?_,s,?_⟩,rfl⟩
  · intro i j
    refine (u.frame.order i j).trans ?_
    exact (congrArg (fun r => r i j) (Axis.order_product e (represents a) (represents b)).2).to_iff
  intro i j v
  exact congrFun (u.split (top3 Z) (paired i j)
    (Book.Pair.split (K := spaceBook Z) ⟨_,_,s i j⟩)) v

theorem change_of_pairing (e : d.Fits a.src b.src)
    (P : (spaceBook Z).Pairing d.lower a b) :
    Assembly.Change (combined e) (display (d.lower a b)) P.name := by
  obtain ⟨f,m,_⟩ := (Assembly.change_iff (combined e) (display (d.lower a b))).mp rfl
  obtain ⟨Q,l⟩ := pairing_of_change e m
  rw [P.name_unique Q,l]
  exact m

end Register
end
end WeakUnits.Rewriting.Marked
