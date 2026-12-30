module
public import WeakUnits.TamFamilyRelation

@[expose] public section

/-! # Equivalence in small products of Tamsamani objects is coordinatewise -/
namespace WeakUnits.Tamsamani.Recursive.Essential.SmallProducts
open Transfer
universe u
variable {n m : Nat} {I : Type u} {A B : I → Space.{u} n}
    {U : I → Space.{u} (n+1)}

theorem joint_step (ih : Joint.{u} n) (h : ∀ i, T (U i))
    (x y : Obj (product U)) (e : ∀ i, Eqv (U i) (x i) (y i)) :
    Step Eqv (product U) x y := by
  obtain ⟨t,ht⟩ := Classical.skolem.mp (fun i => (one_step (h i) _ _).mp (e i))
  obtain ⟨s,hs⟩ := Classical.skolem.mp ht
  refine ⟨t,s,?_,?_,?_,?_⟩
  · exact joint_relation ih h x y _ _ (fun i => (hs i).1)
  · exact joint_relation ih h y x _ _ (fun i => (hs i).2.1)
  · exact joint_relation ih h x x _ _ (fun i => (hs i).2.2.1)
  exact joint_relation ih h y y _ _ (fun i => (hs i).2.2.2)

theorem joint (n : Nat) : Joint.{u} n := by
  induction n with
  | zero => exact fun _ _ _ h => funext h
  | succ n ih => exact fun h x y e => .step (joint_step ih h x y e)

theorem coordinatewise (h : ∀ i, T (A i)) (x y : Obj (product A)) :
    Eqv (product A) x y ↔ ∀ i, Eqv (A i) (x i) (y i) :=
  ⟨fun e i => eqv_map (proj A i) e,joint n h x y⟩

end WeakUnits.Tamsamani.Recursive.Essential.SmallProducts
