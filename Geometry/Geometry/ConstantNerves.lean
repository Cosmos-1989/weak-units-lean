module
public import Geometry.LoopActions
public import Geometry.Realization
public import WeakUnits.NerveContraction

@[expose] public section

/-! # Realization of nullhomotopies through a constant functor -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

variable {Z : Pasting.Simp}
variable {J K : Ordinary.Category.{0,0}}

theorem realize_comp (f : Pasting.Map X Y) (g : Pasting.Map Y Z) :
    realize (f.thenMap g) = realize f ≫ realize g := by
  unfold realize
  rw [arrow_comp,SSet.toTop.map_comp]

theorem realize_id (X : Pasting.Simp) :
    realize (Pasting.identity X) = 𝟙 _ := SSet.toTop.map_id _

theorem Loops.null {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A,B)} (h : f.Nullhomotopic) {x : A} (p : FundamentalGroup A x) :
    FundamentalGroup.map f x p = 1 := by
  obtain ⟨y,h⟩ := h
  exact along h p (through (ContinuousMap.const A ()) (ContinuousMap.const Unit y) p)

def constantVertex (v : K.Obj) : Pasting.Map (Pasting.discrete Unit) (Bar.nerve K) :=
  ⟨fun _ => Bar.String.const v _,fun _ _ => rfl⟩

theorem constant_nerve (J : Ordinary.Category.{0,0}) (v : K.Obj) :
    (realize (Bar.induced (Bar.fix J v))).hom.Nullhomotopic := by
  have := point_contractible
  have e : Bar.induced (Bar.fix J v) =
      (Fillers.terminate (Bar.nerve J)).thenMap (constantVertex v) := rfl
  rw [e,realize_comp]
  exact ((id_nullhomotopic (space (Pasting.discrete Unit))).comp_left
    (realize (Fillers.terminate (Bar.nerve J))).hom).comp_right (realize (constantVertex v)).hom

theorem null_fixed {f : Pasting.Map (Bar.nerve J) (Bar.nerve K)} {v : K.Obj}
    (h : Pasting.Homotopic f (Bar.induced (Bar.fix J v))) :
    (realize f).hom.Nullhomotopic := by
  obtain ⟨u,e⟩ := constant_nerve J v
  exact ⟨u,(realize_homotopic h).trans e⟩

theorem contracted_nerve (h : Bar.Contracts J) : ContractibleSpace (space (Bar.nerve J)) := by
  have k := null_fixed h.eq
  rw [realize_id] at k
  exact (contractible_iff_id_nullhomotopic _).mpr k

end
end WeakUnits.Geometry
