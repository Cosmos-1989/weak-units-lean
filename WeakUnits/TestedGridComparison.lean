module
public import WeakUnits.TestedWreathComparison

@[expose] public section

/-! # Grid factorizations in any three complete Segal localizations -/
namespace WeakUnits.Theta.Direct.Tested
open Cells.Algebraic
open Tamsamani (Space)
open Tamsamani.Recursive.Essential (tupleSets)
open Ordinary (RelFun)
open Rezk.Kan Rezk.Kan.MG Rezk.Kan.MG.Universal
open Grid
open Positive.Rect.Direct (models)
noncomputable section
variable {n : Nat} {A B Z : Space.{1} 1}
    {i : Tamsamani.Hom (ordinary (spaces n)) A}
    {j : Tamsamani.Hom (ordinary (models n)) B}
    {k : Tamsamani.Hom (ordinary (tupleSets.{0} n)) Z}
theorem proposition_15_1 (w : Localizes k) (v : Localizes j) :
    Nonempty (LiftPair (completeGrid n) (components n) k j) :=
  lift_pair (Grid.proposition_15_1 n).diagrams w v

/-- The restriction and discretization equivalences can be taken in
independently specified models. Both composites represent the prescribed
tuple comparison, including the backwards functor. -/
theorem grid_factorization (u : Localizes i) (v : Localizes j) (w : Localizes k) :
    ∃ (p : LiftPair (restrictGrid n) (extendGrid n) i j)
      (q : LiftPair (completeGrid n) (components n) k j),
      (∃ r : LiftPair (toSets n) (fromSets n) i k,
        r.f = p.f.comp q.g ∧ r.g = q.f.comp p.g) ∧
      ∀ r : LiftPair (toSets n) (fromSets n) i k,
        Homotopic r.f (p.f.comp q.g) ∧ Homotopic r.g (q.f.comp p.g) := by
  obtain ⟨p⟩ := lift_pair (Grid.theta_grid n).diagrams u v
  obtain ⟨q⟩ := proposition_15_1 w v
  let rev : LiftPair (components n) (completeGrid n) j k :=
    ⟨q.g,q.f,q.right,q.left,q.counit,q.unit⟩
  exact ⟨p,q,⟨p.comp rev,rfl,rfl⟩,fun r => r.agreement (p.comp rev) u w⟩

theorem grid_models (n : Nat) :
    ∃ (A B Z : Space.{1} 1)
      (i : Tamsamani.Hom (ordinary (spaces n)) A)
      (j : Tamsamani.Hom (ordinary (models n)) B)
      (k : Tamsamani.Hom (ordinary (tupleSets.{0} n)) Z),
      Localizes i ∧ Localizes j ∧ Localizes k ∧
      Nonempty (LiftPair (restrictGrid n) (extendGrid n) i j) ∧
      Nonempty (LiftPair (completeGrid n) (components n) k j) ∧
      Nonempty (LiftPair (toSets n) (fromSets n) i k) := by
  obtain ⟨A,i,u⟩ := existence (spaces n)
  obtain ⟨B,j,v⟩ := existence (models n)
  obtain ⟨Z,k,w⟩ := existence (tupleSets n)
  obtain ⟨p,q,⟨r,_⟩,_⟩ := grid_factorization u v w
  exact ⟨A,B,Z,i,j,k,u,v,w,⟨p⟩,⟨q⟩,⟨r⟩⟩

end
end WeakUnits.Theta.Direct.Tested
