module
public import WeakUnits.NaturalVariableBoundary
public import WeakUnits.VariableMappingCriterion
public import WeakUnits.NestedPaths

@[expose] public section

/-! # Variable families of natural paths without a global fibration assumption -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Pasting.Fillers
open Pasting (Map Simp Arrow PartialMap Sub HEquiv)
variable {J : Category.{0,0}} {C : Cat}
    {L M : Source J C} {T : Target J C} {X Y K : Simp} {U : Sub K}
open Pasting.Arc (border)
open Site.PathRestriction (Solves of_trivial_push)

theorem solves_iff (p : Map X Y) (e : Fin 2 → X.obj 0) :
    Solves p e ↔ Uniform p (border e) := by
  rw [FixedMaps.uniform_iff (endpoints p e)]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro g u
  have w : Acyclic (Extensions p e g) := of_trivial_push e h g u
  exact ⟨edge (Classical.choice (Acyclic.point w)),w,Acyclic.contraction w⟩

theorem uniform_paths (i : SourceMap L M) (e : Fin 2 → (maps M T).obj 0)
    (h : Retractable T) (g : ∀ {a b} (j : J.Hom a b),
      Solves (along (i.val b) (T.obj a)) (fun x => (cross M T j).app (e x))) :
    Solves (project i T) e := by
  apply (solves_iff _ e).mpr
  apply natural_uniform i _ h
  intro a b j
  rw [endpoints]
  exact (solves_iff _ _).mp (g j)

end WeakUnits.Theta.Indexed
