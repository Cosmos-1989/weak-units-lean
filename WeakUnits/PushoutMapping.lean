module
public import WeakUnits.Cobase
public import WeakUnits.RelativeFibreTest
public import WeakUnits.KanMappingSpaces

@[expose] public section

/-! # Mapping out of a pushout and change of a diagram along a monomorphism -/

namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex HEquiv KanObject TrivialFibration)
variable {C : Cat} {X Y Z T R : Pre C} {K : Simp}
namespace SmallObject
noncomputable section

variable {a : Transform X Y} {b : Transform X Z} {c : Transform Y T} {d : Transform Z T}

namespace Pushout
open Cotensor (evaluate transpose)

theorem transpose_pre (a : Transform X Y) (f : Transform (Y.tensor K) R) :
    a.thenMap (transpose f) = transpose ((a.tensor K).thenMap f) :=
  Transform.ext fun x _ t => Map.ext fun {m} p =>
    congrArg (fun z => (f.val x).app (m := m) (z,p.1)) ((a.val x).natural p.2 t).symm

theorem tensor (h : Pushout a b c d) (K : Simp) :
    Pushout (a.tensor K) (b.tensor K) (c.tensor K) (d.tensor K) := by
  refine ⟨congrArg (fun t => Transform.tensor t K) h.comm,?_,?_⟩
  · intro R f g e
    obtain ⟨u,l,r⟩ := h.glue (transpose f) (transpose g)
      ((transpose_pre _ _).trans ((congrArg transpose e).trans (transpose_pre _ _).symm))
    exact ⟨evaluate u,(congrArg evaluate l).trans (Cotensor.right f),
      (congrArg evaluate r).trans (Cotensor.right g)⟩
  · intro R f g l r
    have w : transpose f = transpose g :=
      h.unique ((transpose_pre _ _).trans ((congrArg transpose l).trans (transpose_pre _ _).symm))
        ((transpose_pre _ _).trans ((congrArg transpose r).trans (transpose_pre _ _).symm))
    exact (Cotensor.right f).symm.trans ((congrArg evaluate w).trans (Cotensor.right g))

def maps (h : Pushout a b c d) (R : Pre C) :
    Map (T.maps R) (Pasting.Fork.obj (a.into R) (b.into R)) :=
  Pasting.Fork.pair (c.into R) (d.into R) (fun f =>
    congrArg (fun t => (Transform.tensor t _).thenMap f) h.comm)

theorem maps_equiv (h : Pushout a b c d) (R : Pre C) : HEquiv (h.maps R) := by
  apply HEquiv.of_trivial
  apply TrivialFibration.of_bijective
  · intro n f g e
    exact (h.tensor (simplex n)).unique (congrArg Pasting.Fork.Pair.fst e) (congrArg Pasting.Fork.Pair.snd e)
  intro n p
  obtain ⟨u,l,r⟩ := (h.tensor (simplex n)).glue p.fst p.snd p.meet
  exact ⟨u,Pasting.Fork.Pair.ext l r⟩

/-- In each injective target the restriction to the new copy of Y is a
homotopy equivalence. No objectwise fibrancy is required of the inputs. -/
theorem change (h : Pushout a b c d) (i : Mono a) (e : ∀ t, HEquiv (b.val t))
    (k : InjectiveFibrant R) : HEquiv (c.into R) := by
  have v : Pasting.KanFibration (a.into R) := Positive.Entire.kan i k
  have w : HEquiv (Pasting.Fork.first (a.into R) (b.into R)) :=
    Pasting.MappingPath.by_fibres (Pasting.Fork.last (a.into R) (b.into R)) (a.into R)
      (f := Pasting.Fork.first _ _) (g := b.into R) (fun t => t.meet)
      (Pasting.MappingPath.right_kan v) v (Positive.Entire.mapping_kan _ k)
      (Positive.Entire.mapping_kan _ k) (Positive.Entire.into_equiv e k)
      (Pasting.MappingPath.first_equiv)
  exact (h.maps_equiv R).comp w

end Pushout

end
end SmallObject
end WeakUnits.Theta
