module
public import WeakUnits.ScriptProductOrder

@[expose] public section

/-! # Unique identification of occurrences in any two readings -/
namespace WeakUnits.Rewriting.Syntax
open Marked
variable {P : Rules} {Z : Three P} {I J K L : Type} {d : Axis} {w : Slot}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}

/-- Forget all names, keeping only the actions and their order. -/
def unnamed (p : Script Z I) : Script Z Unit := p.map fun t => ((),t.2)

theorem unnamed_iff : Turns (unnamed p) (unnamed q) ↔ Exchange3 (plain p) (plain q) := by
  have e {A : Type} (s : Script Z A) : plain (unnamed s) = plain s := by
    simp [plain,unnamed,Function.comp_def]
  rw [turns_iff]
  constructor
  · intro h
    simpa only [e] using h.forget
  intro h
  obtain ⟨s,m,t⟩ := lift_exchange (s := unnamed p) h (e _)
  have id (s : Script Z Unit) : unnamed s = s := by
    induction s with
    | nil => rfl
    | cons a s ih => exact congrArg (List.cons a) ih
  have eq : s = unnamed q := by
    calc
      s = unnamed s := (id s).symm
      _ = (plain s).map (fun a => ((),a)) := by simp [unnamed,plain,Function.comp_def]
      _ = unnamed q := by rw [t]; simp [unnamed,plain,Function.comp_def]
  exact eq ▸ m

/-- The naming change is forced, invertible and an order isomorphism. -/
theorem identification [DecidableEq I] [DecidableEq J]
    (r : Executes x p x') (m : Enumerates (labels p)) (n : Enumerates (labels q))
    (u : Turns (unnamed p) (unnamed q)) :
    ∃ f : I → J, Renames f p q ∧ (∀ g, Renames g p q → g = f) ∧
      (∀ i j, Earlier q (f i) (f j) ↔ Earlier p i j) ∧
      ∃ g : J → I, Renames g q p ∧ (∀ i, g (f i) = i) ∧ ∀ j, f (g j) = j := by
  let a : Path3 Z := ⟨x,x',plain p,executes_iff.mp r⟩
  have l : Realizes p (Cell3.ofPath a) := ⟨m,a,rfl,rfl⟩
  have b : Realizes q (Cell3.ofPath a) := ⟨n,Cell3.presents_iff.mpr (unnamed_iff.mp u)⟩
  obtain ⟨f,h⟩ := l.identify b
  obtain ⟨g,v,i,j⟩ := h.inverse l b
  refine ⟨f,turns_iff.mpr h,fun _ t => Identifies.unique m n (turns_iff.mp t) h,?_,
    g,turns_iff.mpr v,i,j⟩
  rw [earlier_eq,earlier_eq]
  exact h.iso l b

end WeakUnits.Rewriting.Syntax
