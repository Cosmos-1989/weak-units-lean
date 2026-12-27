module
public import Geometry.MarkedProjection

@[expose] public section

/-! # Restricting a homotopy equivalence to unions of path components -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open scoped unitInterval

namespace Saturated
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y}

def Stable (S : Set X) := ∀ ⦃x y : X⦄, Joined x y → (x ∈ S ↔ y ∈ S)

theorem preimage (s : Stable T) (f : C(X,Y)) : Stable (f ⁻¹' T) :=
  fun _ _ h => s (h.map f.continuous)

def map (f : C(X,Y)) (g : ∀ x, x ∈ S → f x ∈ T) : C(S,T) :=
  ⟨fun x => ⟨f x.val,g x.val x.property⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

theorem lift_inverse (s : Stable S) {f : C(X,X)} (F : f.Homotopic (ContinuousMap.id X))
    (g : C(S,S)) (p : ∀ x : S, (g x).val = f x.val) :
    g.Homotopic (ContinuousMap.id S) := by
  obtain ⟨H⟩ := F
  have u (x : S) (t : I) : H (t,x.val) ∈ S := by
    have a : Joined (H (t,x.val)) x.val := by
      let γ := Based.track H x.val
      exact ⟨(γ.truncateOfLE t.property.2).cast (γ.extend_extends' t).symm γ.extend_one.symm⟩
    exact (s a).mpr x.property
  refine ⟨⟨⟨fun z => ⟨H (z.1,z.2.val),u z.2 z.1⟩,?_⟩,?_,?_⟩⟩
  · exact (H.continuous.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  · exact fun x => Subtype.ext ((H.apply_zero x.val).trans (p x).symm)
  · exact fun x => Subtype.ext (H.apply_one x.val)

theorem restrict (t : Stable T) {f : C(X,Y)} (h : MarkedSpace.IsEquivalence f)
    (g : C(S,T)) (p : ∀ x : S, (g x).val = f x.val) (m : ∀ x, x ∈ S ↔ f x ∈ T) :
    MarkedSpace.IsEquivalence g := by
  obtain ⟨e,rfl⟩ := h
  have s : Stable S := fun x y j =>
    (m x).trans ((t (j.map e.continuous)).trans (m y).symm)
  have q (y : Y) (b : y ∈ T) : e.invFun y ∈ S := by
    obtain ⟨H⟩ := e.right_inv
    exact (m _).mpr ((t ⟨Based.track H y⟩).mpr b)
  let l : C(T,S) := map e.invFun q
  refine ⟨⟨g,l,lift_inverse s e.left_inv _ ?_,lift_inverse t e.right_inv _ ?_⟩,rfl⟩
  · intro x
    exact congrArg e.invFun (p x)
  · intro y
    exact p (l y)

end Saturated
end
end WeakUnits.Geometry
