module
public import Geometry.CornerAdjunction
public import Geometry.AcyclicLifting

@[expose] public section

/-! # The enriched restriction of a fibration along a cofibration -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PushoutProduct
variable {I : Theta.Cat} {A B X Y : Full I} {K L : SSet.{0}}
  (u : A ⟶ B) (i : K ⟶ L) (p : X ⟶ Y)
open SSet.modelCategoryQuillen
open WeakUnits.Geometry.Sites.Recognition (acyclic model)
variable (P : Presented I)

theorem ordinary (m : Mono u) (k : (acyclic P).rlp p) :
    Small.Anodyne.rlp (restriction u p) := by
  intro K L i e
  exact restriction_lifts u i p m e.1 (k _ ⟨monic u i, right u i P e.1 e.2⟩)

theorem acyclic_source (m : acyclic P u) (k : (acyclic P).rlp p) :
    Small.Trivial (restriction u p) := by
  intro K L i n
  exact restriction_lifts u i p m.1 n (k _ ⟨monic u i, left u i P m.1 n m.2⟩)

theorem acyclic_target (m : Mono u) (k : (MorphismProperty.monomorphisms (Full I)).rlp p) :
    Small.Trivial (restriction u p) := by
  intro K L i n
  exact restriction_lifts u i p m n (k _ (monic u i))

theorem enriched (m : Mono u) (k : (acyclic P).rlp p) :
    Pasting.KanFibration (extract (restriction u p)) ∧ Fibration (restriction u p) :=
  ⟨Small.kan_of_lifting _ (ordinary u p P m k),Small.fibration_of_lifting _ (ordinary u p P m k)⟩

theorem sm7 : letI := model P
    Cofibration u → Fibration p →
    Fibration (restriction u p) ∧
      ((WeakEquivalence u ∨ WeakEquivalence p) →
        Small.Trivial (restriction u p) ∧ Small.weak (restriction u p)) := by
  let := model P
  intro a b
  have m := (Recognition.left P u).mp a
  have k := (Recognition.fibration P p).mp b
  refine ⟨(enriched u p P m k).2,fun e => ?_⟩
  suffices q : Small.Trivial (restriction u p) from ⟨q,Small.trivial_weak _ q⟩
  rcases e with l | r
  · exact acyclic_source u p P ⟨m,(Recognition.equivalences P u).mp l⟩ k
  apply acyclic_target u p m
  rw [← Recognition.trivial_fibrations P]
  exact (mem_trivialFibrations_iff p).mpr ⟨b,r⟩

end PushoutProduct
end
end WeakUnits.Geometry.Sites
