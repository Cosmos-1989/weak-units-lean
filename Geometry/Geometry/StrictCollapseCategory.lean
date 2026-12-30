module
public import Geometry.StrictComputadCharts
public import WeakUnits.StrictCollapseDescent

@[expose] public section

/-! # Initiality of the strict collapse among all factorizations -/
namespace WeakUnits.Geometry.Subdivision.StrictReductions
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
noncomputable section
variable {V : Cartesian} {n : ℕ} {D : Description V n} {A : V.Obj} {x : (theta n).Obj}
  {a : V.Hom (D.shape x) A}

/-- No splitness, activity or minimality is imposed on the first map. -/
structure Factor (D : Description V n) {A : V.Obj} {x : (theta n).Obj}
    (a : V.Hom (D.shape x) A) where
  shape : (theta n).Obj
  map : V.Hom (D.shape x) (D.shape shape)
  label : V.Hom (D.shape shape) A
  preserves : D.OnGenerators label
  comp : V.mul map label = a

abbrev Hom (p q : Factor D a) :=
  {u : V.Hom (D.shape p.shape) (D.shape q.shape) //
    V.mul p.map u = q.map ∧ V.mul u q.label = p.label}

instance : SmallCategory (Factor D a) where
  Hom := Hom
  id p := ⟨V.one _,V.right _,V.left _⟩
  comp {p q t} f g := ⟨V.mul f.val g.val,
    by rw [← V.assoc,f.property.1,g.property.1],
    by rw [V.assoc,g.property.2,f.property.2]⟩
  id_comp f := Subtype.ext (V.left f.val)
  comp_id f := Subtype.ext (V.right f.val)
  assoc f g u := Subtype.ext (V.assoc f.val g.val u.val)

def canonical (r : D.ReductionOf a) : Factor D a :=
  ⟨r.shape,r.collapse,r.label,r.generators,r.recovers⟩

def presentation (r : D.ReductionOf a) : StrictChart D (V.mul (D.principal x) a) :=
  ⟨r.shape,r.label,r.generators,r.principal⟩

def initial (k : Dimension.Effective (D.tests.nerve A)) (r : D.ReductionOf a) :
    Limits.IsInitial (canonical r) := by
  refine Limits.IsInitial.ofUniqueHom (fun p => ?_) ?_
  · let h := r.descend k p.preserves p.comp
    exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩
  · intro p f
    exact Subtype.ext (D.shrink_cancel r.split (f.property.1.trans
      (r.descend k p.preserves p.comp).choose_spec.1.symm))

theorem refines {p q : Factor D a} (f : p ⟶ q) : D.OnGenerators f.val := by
  apply (D.nondegenerate_iff (D.shape_effective q.shape) _).mpr
  rw [← D.on_decode f.val,← D.represented_on]
  apply Fibre.nd_image
  exact factor_nd (Dimension.on_generators ((D.generators_iff _).mp p.preserves))
    ((congrArg (fun g => V.mul g q.label) (D.on_decode f.val)).trans f.property.2)

theorem split_iff (k : Dimension.Effective (D.tests.nerve A)) (p : Factor D a) :
    D.Shrinks p.map ↔ Nonempty (Limits.IsInitial p) := by
  constructor
  · intro h
    exact ⟨initial k ⟨p.shape,p.map,p.label,h,p.preserves,p.comp⟩⟩
  rintro ⟨h⟩
  obtain ⟨r⟩ := D.hasReduction k a
  obtain ⟨s,u⟩ := r.split
  let f := (initial k r).to p
  let g := h.to (canonical r)
  have m : V.mul g.val f.val = V.one (D.shape p.shape) :=
    congrArg (fun t : p ⟶ p => t.val) (h.hom_ext (g ≫ f) (𝟙 p))
  refine ⟨V.mul g.val s,?_⟩
  have v : V.mul r.collapse f.val = p.map := f.property.1
  have t : V.mul s p.map = f.val :=
    (congrArg (V.mul s) v.symm).trans ((V.assoc s r.collapse f.val).symm.trans
      ((congrArg (fun b => V.mul b f.val) u).trans (V.left f.val)))
  exact (V.assoc g.val s p.map).trans ((congrArg (V.mul g.val) t).trans m)

variable (P : Globes.Internal.Computad)

theorem lemma_5_2 {y : (theta 3).Obj} (a : (strict 3).Hom ((description 3).shape y) P.T) :
    ∃! r : (description 3).ReductionOf a,
      Nonempty (Limits.IsInitial (canonical r)) ∧
      ∀ p : Factor (description 3) a, ∀ t : (description 3).ReductionOf p.map,
        t.shape = r.shape ∧ HEq t.collapse r.collapse ∧
        HEq ((strict 3).mul t.label p.label) r.label := by
  obtain ⟨r⟩ := (description 3).hasReduction P.effective a
  exact ⟨r,⟨⟨initial P.effective r⟩,fun p t => r.same P.effective p.preserves p.comp t⟩,
    fun s _ => s.uniq r⟩

end
end WeakUnits.Geometry.Subdivision.StrictReductions
