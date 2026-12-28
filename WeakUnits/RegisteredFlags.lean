module
public import WeakUnits.CanonicalOccurrences
public import WeakUnits.BasedOrder

@[expose] public section

/-! # The strict ideal flags on the occurrence sets used by the subdivision functor -/

namespace WeakUnits.Rewriting.Computad
open Cube Marked Orders Histories Words Factorizations Cutting
open Marked.Register (Event history represents display)
variable {P : Rules} {Z : Three P} {C : Computad Z}
    {x y z : C.graph.Obj}
noncomputable section
namespace Occurrences

abbrev E (a : C.Top x y) := Event a.val
abbrev R (a : C.Top x y) := Register.order a.val
abbrev data (a : C.Top x y) := (spaceBook Z).D a.val
abbrev run (a : C.Top x y) := (data a).run

def cuts (a : C.Top x y) (l : List (C.Top x y)) (u : List (E a → Bool)) :=
  (data a).Matches (strip l) u

structure Flags (a : C.Top x y) : Prop where
  strings : ∀ l, C.TopString l a ↔ ∃ u, cuts a l u ∧ ∀ v, cuts a l v → v = u
  chains : ∀ u, Chain (R a) u ↔ ∃ l, cuts a l u ∧ ∀ k, cuts a k u → k = l
  trivial : ∀ l u, cuts a l u → (l = [a] ↔ u = [])
  refine : ∀ l k u v, cuts a l u → cuts a k v →
    (Finer (model3 Z) a.val (strip l) (strip k) ↔ u.Sublist v)

theorem flags (a : C.Top x y) (h : a ≠ C.id₃ (C.src a)) : Flags a := by
  obtain ⟨w,c,t,r⟩ := (data a).classification (top3 Z) ((genuine a).mp h)
  refine ⟨fun l => (string_iff a l).trans (w _),?_,?_,fun _ _ _ _ k l => r _ _ _ _ k l⟩
  · intro u
    constructor
    · intro m
      obtain ⟨l,k,b⟩ := (c u).mp m
      have v := (top3 Z).product_iff.mpr ((data a).matches_factors k)
      obtain ⟨q,rfl,_⟩ := lift_product (C := C) v a.property
      exact ⟨q,k,fun _ s => strip_inj (b _ s)⟩
    rintro ⟨l,m,_⟩
    exact (data a).matches_chain m
  intro l u m
  exact Iff.trans (show l = [a] ↔ strip l = [a.val] from
    ⟨fun h => h ▸ rfl,fun j => strip_inj (show strip l = strip [a] from j)⟩) (t _ _ m)

end Occurrences
end
end WeakUnits.Rewriting.Computad
