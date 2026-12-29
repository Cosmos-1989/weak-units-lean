module
public import Geometry.PlainPrismRealization

@[expose] public section

/-! # Realizing a relative comparison by families of natural homotopies -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

variable {X : SetPre (Augmented.cat W)} {A B : Part X} {R : Pre (Augmented.cat W)}
open Inert (domain includePart)

open Diagrams.Families (requested Prisms decodePrism Fills fills_of_iso)
variable (h : Concrete.NoExtra A) (k : Concrete.NoExtra B)
    (v : Below A B) (e : Fin 2 → (Site.space B R).obj 0) (g : (Site.space A R).obj 1)

def Joins {D E T : PositiveDiagram W} (v : D ⟶ E) (g : tensorValue D Δ[1] ⟶ T)
    (a b : E ⟶ T) : Prop :=
  ∃ u : tensorValue E Δ[1] ⟶ T, time E 0 ≫ u = a ∧ time E 1 ≫ u = b ∧
    paramMap v (𝟙 Δ[1]) ≫ u = g

structure Comparison {D E T : PositiveDiagram W} (v : D ⟶ E) (e : Fin 2 → (E ⟶ T)) :
    Prop where
  moving : Varying v e
  fixed : ∀ g : tensorValue D Δ[1] ⟶ T, (∀ j, v ≫ e j = time D j ≫ g) →
    Joins v g (e 0) (e 1) ∧ Fills (solutions v e g) ∧ ContractibleSpace (toTop.obj (solutions v e g))

theorem joins_iff (a b : (Site.space B R).obj 0) :
    Pasting.Arc.Joins (select R v) g a b ↔
      Joins (includePart v) (tracks h R g) (vertices k R a) (vertices k R b) := by
  constructor
  · rintro ⟨p,rfl,rfl,rfl⟩
    exact ⟨tracks k R p,at_time _ _ _,at_time _ _ _,(along_track _ _ _ _).symm⟩
  rintro ⟨u,l,r,t⟩
  obtain ⟨p,rfl⟩ := (tracks k R).surjective u
  exact ⟨p,(vertices k R).injective ((at_time k p 0).symm.trans l),
    (vertices k R).injective ((at_time k p 1).symm.trans r),
    (tracks h R).injective ((along_track h k v p).trans t)⟩

include h in
theorem realize (s : PathRestriction.Solves (select R v) e) :
    Comparison (includePart v) (fun j => vertices k R (e j)) := by
  refine ⟨varying h k v e s,?_⟩
  intro w r
  obtain ⟨g,rfl⟩ := (tracks h R).surjective w
  have eq (j) : (select R v).app (e j) = Pasting.Arc.atEnd g j := by
    apply (vertices h R).injective
    exact (along_vertex h k v (e j)).trans ((r j).trans (at_time h g j))
  obtain ⟨⟨q,t,u⟩,a,_⟩ := s.2 g eq
  have hc := acyclic_space a
  exact ⟨(joins_iff h k v g _ _).mp ⟨q,t 0,t 1,u⟩,fills_of_iso _ (prismIso h k v e g) a,
    (solutionHomeo h k v e g).symm.contractibleSpace⟩

end Prescribed
end
end WeakUnits.Geometry.Sites
