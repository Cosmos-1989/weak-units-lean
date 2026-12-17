module
public import WeakUnits.SkeletonProjection

@[expose] public section

/-! # Full faithfulness of the lower Θ inclusion and the counit isomorphism -/
namespace WeakUnits.Theta
open Site
variable {C D : Cat}

structure FullyFaithful (F : Fun C D) : Prop where
  full : ∀ {x y} (f : D.hom (F.obj x) (F.obj y)), ∃ u : C.hom x y, F.map u = f
  faithful : ∀ {x y}, Function.Injective (@F.map x y)

theorem FullyFaithful.slots {F : Fun C D} (h : FullyFaithful F) : FullyFaithful F.slots := by
  constructor
  · intro x y f
    change Hom (F.onShape x) (F.onShape y) at f
    refine ⟨⟨f.outer,fun i j k => (h.full (x := x.slot i) (y := y.slot j)
      (f.inner i j k)).choose⟩,Hom.ext rfl ?_⟩
    intro i j k l
    exact (h.full (f.inner i j l)).choose_spec
  intro x y f g e
  have outer := congrArg Hom.outer e
  refine Hom.ext outer ?_
  intro i j k l
  apply h.faithful
  have agree {a b : Hom (F.onShape x) (F.onShape y)} (w : a = b) (u v) :
      a.inner i j u = b.inner i j v := by cases w; rfl
  exact agree e k l

namespace Reduction
variable {H : Reduction C D}

theorem inclusion (n : Nat) : FullyFaithful (top n).i := by
  induction n with
  | zero =>
    constructor
    · intro x y f
      exact ⟨(),((theta 1).unique _).trans ((theta 1).unique f).symm⟩
    exact fun {_ _ _ _} _ => rfl
  | succ n ih => exact ih.slots

noncomputable def inverse (h : FullyFaithful H.i) (x : D.Obj) :=
  (h.full (H.projection (H.i.obj x))).choose

theorem lift_inverse (h : FullyFaithful H.i) (x : D.Obj) :
    H.i.map (inverse h x) = H.projection (H.i.obj x) :=
  (h.full _).choose_spec

theorem counit_left (h : FullyFaithful H.i) (x : D.Obj) :
    D.mul (inverse h x) (H.counit x) = D.unit x := by
  apply h.faithful
  rw [H.i.comp,lift_inverse,H.triangle_i,H.i.ident]

theorem counit_right (h : FullyFaithful H.i) (x : D.Obj) :
    D.mul (H.counit x) (inverse h x) = D.unit _ := by
  unfold counit
  rw [← H.target,lift_inverse,C.left]
  exact H.lower _

theorem inverse_natural (h : FullyFaithful H.i) {x y} (f : D.hom x y) :
    D.mul f (inverse h y) = D.mul (inverse h x) (H.r.map (H.i.map f)) := by
  apply h.faithful
  rw [H.i.comp,H.i.comp,lift_inverse,lift_inverse,H.projection_natural]

noncomputable def restricted (h : FullyFaithful H.i) (K : SetPre D) :
    SetIso K ((K.pull H.r).pull H.i) where
  to :=
    { app := fun t => K.res (H.counit _) t
      natural := fun f t => by
        change K.res _ (K.res _ t) = K.res _ (K.res _ t)
        erw [K.comp,K.comp,H.counit_natural] }
  inv :=
    { app := fun t => K.res (inverse h _) t
      natural := fun f t => by
        change K.res _ (K.res _ t) = K.res _ (K.res _ t)
        erw [K.comp,K.comp,inverse_natural] }
  left := fun t => (K.comp _ _ t).trans
    ((congrArg (fun g => K.res g t) (counit_left h _)).trans (K.ident _))
  right := fun t => (K.comp _ _ t).trans
    ((congrArg (fun g => K.res g t) (counit_right h _)).trans (K.ident _))

end Reduction
end WeakUnits.Theta
