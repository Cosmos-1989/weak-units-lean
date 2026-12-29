module
public import Geometry.ModelPresentations

@[expose] public section

/-! # Local fibrations between local objects are exactly the original fibrations -/
namespace WeakUnits.Geometry.Sites.Recognition
open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra
open Theta
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I}
  {P Q : Presented I}

theorem forget_fibration (h : ∀ T, Q.models T → P.models T) :
    (acyclic Q).rlp ≤ (acyclic P).rlp := by
  intro X Y p a A B i b
  exact a i ⟨b.1,monotone h _ b.2⟩

theorem on_local_objects (h : ∀ T, Q.models T → P.models T)
    (x : Q.models X) (y : Q.models Y) (p : X ⟶ Y) :
    (acyclic Q).rlp p ↔ (acyclic P).rlp p := by
  refine ⟨forget_fibration h p,?_⟩
  intro g
  let := model Q
  let d := factorizationData (trivialCofibrations (Full I)) (fibrations (Full I)) p
  have b := (fibrant Q _).mpr y
  have q := (fibration_iff _).mpr d.hp
  have k := (fibrant Q _).mp (isFibrant_of_fibration d.p)
  obtain ⟨m,w⟩ := (mem_trivialCofibrations_iff _).mp d.hi
  have z := ((Q.on_models d.i x k).mp ((equivalences Q _).mp w))
  have t : HasLiftingProperty d.i p :=
    g d.i ⟨(left Q d.i).mp m,P.inverts_pointwise _ z⟩
  exact (fibration Q p).mp ((fibration_iff _).mpr
    (of_retract (RetractArrow.ofRightLiftingProperty d.fac) d.hp))

theorem injective_on_models (Q : Presented I)
    (x : Q.models X) (y : Q.models Y) (p : X ⟶ Y) :
    (acyclic Q).rlp p ↔ (acyclic (Presented.fibrantDiagrams I)).rlp p :=
  on_local_objects (P := Presented.fibrantDiagrams I) (Q := Q)
    (fun _ k {_ _} => Q.agrees.fibrant k) x y p

end
end WeakUnits.Geometry.Sites.Recognition
