module
public import WeakUnits.StrictSplitShapes
public import WeakUnits.PrincipalStrata

@[expose] public section

/-! # Factorizations of strict functors have exactly the same collapse -/
namespace WeakUnits.StrictTower.Description
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {V : Cartesian} {n : Nat} (D : Description V n) {A B : V.Obj} {x y z : (theta n).Obj}

namespace ReductionOf
variable {D} {a : V.Hom (D.shape x) A} (r : D.ReductionOf a)
    {c : V.Hom (D.shape z) A} {f : V.Hom (D.shape x) (D.shape z)}

theorem preserves (h : Dimension.Effective (D.tests.nerve A))
    (g : V.Hom (D.shape y) (D.shape r.shape))
    (k : (Support.thetaSystem n).globe y) (j : Nat) :
    D.HasDimension (V.mul g r.label) j ↔ D.HasDimension g j :=
  D.preserves_composites h r.generators g k j

theorem descend (h : Dimension.Effective (D.tests.nerve A))
    (v : D.OnGenerators c) (e : V.mul f c = a) :
    ∃ d : V.Hom (D.shape r.shape) (D.shape z),
      V.mul r.collapse d = f ∧ V.mul d c = r.label ∧ D.OnGenerators d := by
  obtain ⟨p,u⟩ := D.on_full r.collapse
  obtain ⟨g,rfl⟩ := D.on_full f
  have l : Split p := (D.shrink_iff p).mp (u.symm ▸ r.split)
  have t : V.mul (D.on g) c = V.mul (D.on p) r.label := by rw [u,r.recovers,e]
  obtain ⟨d,w,m⟩ := h.same ((D.generators_iff _).mp v) l
    ((D.generators_iff _).mp r.generators) g t
  refine ⟨D.on d,?_,m,?_⟩
  · rw [← u,← D.on_mul,w]
  apply (D.nondegenerate_iff (D.shape_effective z) _).mpr
  rw [← D.represented_on]
  exact Fibre.nd_image _ _
    (factor_nd (Dimension.on_generators ((D.generators_iff _).mp r.generators)) m)

/-- This applies to every presentation through which the given
labelling factors. Equality of reductions is literal on the skeletal
category of shapes. -/
def through (h : Dimension.Effective (D.tests.nerve A))
    (v : D.OnGenerators c) (e : V.mul f c = a) : D.ReductionOf f :=
  ⟨r.shape,r.collapse,(r.descend h v e).choose,r.split,
    (r.descend h v e).choose_spec.2.2,(r.descend h v e).choose_spec.1⟩

theorem through_label (h : Dimension.Effective (D.tests.nerve A))
    (v : D.OnGenerators c) (e : V.mul f c = a) :
    V.mul (r.through h v e).label c = r.label := (r.descend h v e).choose_spec.2.1

theorem same (h : Dimension.Effective (D.tests.nerve A))
    (v : D.OnGenerators c) (e : V.mul f c = a) (s : D.ReductionOf f) :
    s.shape = r.shape ∧ HEq s.collapse r.collapse ∧ HEq (V.mul s.label c) r.label := by
  have u := s.uniq (r.through h v e)
  subst s
  exact ⟨rfl,HEq.rfl,heq_of_eq (r.through_label h v e)⟩

end ReductionOf

theorem lemma_5_2 (k : Dimension.Effective (D.tests.nerve A))
    (a : V.Hom (D.shape x) A) :
    ∃ r : D.ReductionOf a, V.mul (D.principal r.shape) r.label = V.mul (D.principal x) a ∧
      (∀ t : D.ReductionOf a, t = r) ∧
      ∀ {z} (b : V.Hom (D.shape z) A) (f : V.Hom (D.shape x) (D.shape z)),
        D.OnGenerators b → V.mul f b = a →
        ∃ t : D.ReductionOf f, t.shape = r.shape ∧ HEq t.collapse r.collapse ∧
          HEq (V.mul t.label b) r.label := by
  obtain ⟨r⟩ := D.hasReduction k a
  exact ⟨r,r.principal,fun t => t.uniq r,fun b f v e =>
    ⟨_,r.same k v e (r.through k v e)⟩⟩

end
end WeakUnits.StrictTower.Description
