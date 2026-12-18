module
public import WeakUnits.VerticalComponents
public import WeakUnits.PartialParameter
public import WeakUnits.EquivalenceOnFibres
public import WeakUnits.DiscreteProjection

@[expose] public section

/-! # Zero truncation is invariant under equivalences of Kan complexes -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

theorem KanObject.to_discrete (k : KanObject X) {D : Type} (p : Map X (discrete D)) :
    KanFibration p := by
  intro K U V j v a b e
  obtain ⟨t,r⟩ := k j v a
  have l : (t.post p).asMap = b.asMap :=
    ComponentsOf.discrete_unique (S := (⟨fun t => U.has t.val,fun u _ g => U.stable u g⟩ : Sub V.toSimp)) _ _ v (fun z h =>
      (congrArg p.app (val_eq r z.val h)).trans (val_eq e z.val h))
  exact ⟨t,r,PartialMap.ext fun z h => congrArg (fun f => f.app ⟨z,h⟩) l⟩

theorem Truncated.pull (k : KanObject X) {p : Map X Y} (w : HEquiv p) (d : Truncated Y) :
    Truncated X :=
  TrivialFibration.truncated (KanFibration.of_equivalence (KanObject.to_discrete k (p.thenMap Y.quotient))
    (w.comp (.of_trivial d)))

theorem Truncated.iff_of_equiv (k : KanObject X) (l : KanObject Y) {p : Map X Y}
    (w : HEquiv p) : Truncated X ↔ Truncated Y := by
  refine ⟨?_,fun d => d.pull k w⟩
  obtain ⟨q,u,v⟩ := w
  exact fun d => d.pull l (show HEquiv q from ⟨p,v,u⟩)
end WeakUnits.Pasting
