module
public import WeakUnits.IndexedSpaces

@[expose] public section

/-! # Disjoint unions preserve arbitrary small families of equivalences of Kan complexes -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Families
variable {I : Type} {E F : I → Simp}

def sum (E : I → Simp) : Simp where
  obj n := Σ i, (E i).obj n
  act u t := ⟨t.1,(E t.1).act u t.2⟩
  ident t := congrArg (Sigma.mk t.1) ((E t.1).ident t.2)
  comp u v t := congrArg (Sigma.mk t.1) ((E t.1).comp u v t.2)

def add (f : ∀ i, Map (E i) (F i)) : Map (sum E) (sum F) where
  app t := ⟨t.1,(f t.1).app t.2⟩
  natural u t := congrArg (Sigma.mk t.1) ((f t.1).natural u t.2)

theorem sum_of_trivial {f : ∀ i, Map (E i) (F i)} (e : ∀ i, TrivialFibration (f i)) :
    HEquiv (add f) := by
  let c := fun i => Classical.choice (TrivialFibration.contracts (e i))
  refine ⟨add (fun i => (c i).sectionMap),.step ?_,.of_eq
    (Map.ext fun x => congrArg (Sigma.mk x.1) ((c x.1).right x.2))⟩
  exact ⟨fun x t => ⟨x.1,(c x.1).run x.2 t⟩,
    fun u x t => congrArg (Sigma.mk x.1) ((c x.1).natural u x.2 t),
    fun x => congrArg (Sigma.mk x.1) ((c x.1).start x.2),
    fun x => congrArg (Sigma.mk x.1) ((c x.1).finish x.2)⟩

open MappingPath (first last sectionMap)
theorem add_equiv {f : ∀ i, Map (E i) (F i)} (e : ∀ i, HEquiv (f i))
    (k : ∀ i, KanObject (E i)) (l : ∀ i, KanObject (F i)) : HEquiv (add f) := by
  have h : HEquiv (add (fun i => sectionMap (f i))) :=
    HEquiv.cancel_right (sum_of_trivial (f := fun i => first (f i))
      (fun i => MappingPath.trivial _ (l i)))
      (show HEquiv (identity (sum E)) from ⟨identity _,.refl _,.refl _⟩)
  have r : HEquiv (add (fun i => last (f i))) :=
    sum_of_trivial (fun i => MappingPath.end_trivial (k i) (l i) (e i))
  have w : (add (fun i => sectionMap (f i))).thenMap (add (fun i => last (f i))) = add f :=
    Map.ext fun t => congrArg (Sigma.mk t.1)
      (congrArg (fun a => Map.app a t.2) (MappingPath.factored (f t.1)))
  exact w ▸ h.comp r
end Families
end WeakUnits.Pasting
