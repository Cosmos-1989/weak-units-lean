module
public import Geometry.ReadRelativeSpace

@[expose] public section

/-! # Lifts, arbitrary parameter families and realization of prescribed homotopies -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue Fills)
open Diagrams.Families renaming tensorMap → paramMap
open Theta Theta.Site Theta.Positive
open Inert (domain includePart)
noncomputable section
variable {C : Theta.Cat} {W : Wide C} {U : SetPre (Augmented.cat W)}
  {D : Part U} {Y : Pre (Augmented.cat W)}
  {b : Fin 2 → (nerve U ⟶ target Y)}
  {a : tensorValue (domain D) Δ[1] ⟶ target Y}

namespace Reading
variable (w : Reading D b a)

theorem lifts : Joins (embedding D) a (b 0) (b 1) ↔
    ∃ t, (∀ j, Pasting.Arc.atEnd t j = w.ends j) ∧
      (select Y (top D)).app t = w.path := by
  rw [w.joins]
  constructor
  · rintro ⟨t,s,f,h⟩
    refine ⟨t,?_,h⟩
    intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact s
    exact f
  rintro ⟨t,s,h⟩
  exact ⟨t,s 0,s 1,h⟩

theorem fills (h : Pasting.Fillers.Acyclic (Indexed.Extensions (select Y (top D)) w.ends w.path)) :
    Fills (solutions (embedding D) b a) ∧
      ContractibleSpace (toTop.obj (solutions (embedding D) b a)) := by
  have := acyclic_space h
  exact ⟨Diagrams.Families.fills_of_iso _ w.solutionIso h,
    w.solutionHomeo.symm.contractibleSpace⟩

end Reading

end
end WeakUnits.Geometry.Sites.Prescribed
