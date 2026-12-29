module
public import WeakUnits.ParameterCategory
public import WeakUnits.ReflectedMappingTests
public import WeakUnits.SimplicialPullback
public import WeakUnits.KanEquivalence

@[expose] public section

/-! # The mapping complex of commuting squares between trivial cofibrations -/
namespace WeakUnits.Theta.Positive.Comparisons
open Site
open WeakUnits.Pasting SmallObject
open Parameters (Maps const compose)
noncomputable section
variable {C : Cat} {K L : Simp} {n m : Nat}

structure Object (C : Cat) where
  base : Pre C
  target : Pre C
  link : Transform base target
  monic : Mono link
  weak : ∀ x, HEquiv (link.val x)
  left : InjectiveFibrant base
  right : InjectiveFibrant target

variable (X Y : Object C)

abbrev squares := Fork.obj (Y.link.out X.base) (X.link.into Y.target)
abbrev top := Fork.first (Y.link.out X.base) (X.link.into Y.target)
abbrev bottom := Fork.last (Y.link.out X.base) (X.link.into Y.target)

theorem commutes :
    (top X Y).thenMap (Y.link.out X.base) =
      (bottom X Y).thenMap (X.link.into Y.target) := Map.ext fun s => s.meet

theorem restriction {T : Pre C} (k : InjectiveFibrant T) :
    TrivialFibration (X.link.into T) :=
  KanFibration.of_equivalence (Entire.kan X.monic k) (Entire.into_equiv X.weak k)

theorem top_trivial : TrivialFibration (top X Y) :=
  Fork.first_trivial (restriction X Y.right)

theorem bottom_equiv : HEquiv (bottom X Y) := by
  apply HEquiv.cancel_right (HEquiv.of_trivial (restriction X Y.right))
  rw [← commutes]
  exact (HEquiv.of_trivial (top_trivial X Y)).comp
    (Rezk.Kan.Enriched.Reflection.out_equiv Y.weak Y.left Y.right X.base)

theorem projections : TrivialFibration (top X Y) ∧ HEquiv (bottom X Y) ∧
    KanObject (squares X Y) := by
  refine ⟨top_trivial X Y,bottom_equiv X Y,?_⟩
  intro S U V i h a
  obtain ⟨q,e⟩ := Entire.mapping_kan X.base Y.left i h (a.post (top X Y))
  obtain ⟨l,c,_⟩ := top_trivial X Y i a q e.symm
  exact ⟨l,c⟩

end
end WeakUnits.Theta.Positive.Comparisons
