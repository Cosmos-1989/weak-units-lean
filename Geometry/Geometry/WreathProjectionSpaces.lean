module
public import Geometry.WreathResolutions
public import WeakUnits.GridGenerators
public import Geometry.UniversalDeformation
public import Geometry.KanQuillenTests

@[expose] public section

/-! # Contractible lifts and deformation retractions after arbitrary topological base change -/
namespace WeakUnits.Geometry.Localization.Wreath.Resolution
open CategoryTheory Opposite Categories
open scoped Simplicial WeakUnits.Geometry.Sites
open Ordinary (Relative RelFun Change Zigzag)
open Sites (thetaModels intrinsic chooseIntrinsic)
noncomputable section
universe i j
variable {n : ℕ} {I : Relative.{i,j}}
open HomotopicalAlgebra
local instance : ModelCategory SSet.{0} := KanQuillen.model

theorem universal {K L : SSet.{0}} {a : K ⟶ L} (h : Small.Trivial a) :
    Fibrewise.Universal (SSet.toTop.map a).hom := by
  obtain ⟨X,rfl⟩ := Small.ranges K
  obtain ⟨Y,rfl⟩ := Small.ranges L
  have w : Fibrewise.Universal (SSet.toTop.map (arrow (Geometry.extract a))).hom :=
    Fibrewise.universal ((Small.trivial_iff a).mp h)
  have e : arrow (Geometry.extract a) = a := (homEquiv X Y).apply_symm_apply a
  rwa [e] at w

variable {C : Theta.Cat} {P : ObjectProperty (Sites.Full C)}

def Family {A B : RelFun I (Sites.models P)} (p : Change A B) :=
  ∀ x t,
    let f := (p.val x).hom.app t
    (Fibration f ∧ WeakEquivalence f) ∧ Fibrewise.Universal (SSet.toTop.map f).hom

theorem family_iff {A B : RelFun I (Sites.models P)} (p : Change A B) :
    Family p ↔ Lifts p :=
  ⟨fun h x t => (KanQuillen.acyclic_fibration_iff _).mp (h x t).1,
    fun h x t => ⟨(KanQuillen.acyclic_fibration_iff _).mpr (h x t),universal (h x t)⟩⟩

theorem families {M : Theta.Pre C → Prop} (d : Sites.Describes P M)
    (t : Theta.Positive.Theory M) (A B : RelFun I (Sites.models P)) :
    Zigzag A B ↔ ∃ (H : RelFun I (Sites.models P)) (p : Change H A) (q : Change H B),
      Family p ∧ Family q := by
  simp only [family_iff]
  exact resolves d t A B

theorem theta_families (A B : RelFun I (thetaModels n)) :
    Zigzag A B ↔ ∃ (H : RelFun I (thetaModels n)) (p : Change H A) (q : Change H B),
      Family p ∧ Family q :=
  families (Sites.theta_description n) (Theta.Positive.Theory.truncated n) A B

theorem folded_families (A B : RelFun I (Sites.foldedModels n)) :
    Zigzag A B ↔ ∃ (H : RelFun I (Sites.foldedModels n)) (p : Change H A) (q : Change H B),
      Family p ∧ Family q :=
  families (Sites.iterated_description n) (Theta.Positive.Rect.Multi.Presentation.top n) A B

end
end WeakUnits.Geometry.Localization.Wreath.Resolution
