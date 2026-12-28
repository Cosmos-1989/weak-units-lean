module
public import Geometry.PrescribedComponents

@[expose] public section

/-! # Restriction of the pullback to the lower site recovers the input simplicially -/

namespace WeakUnits.Geometry.Sites.Skeleton.Prescribed
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {n : ℕ} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

def lowerMap : simplicial N.const ⟶ res (Reduction.top n).i ⋙ simplicial (assigned a) :=
  transform ((Reduction.top n).restrict (F := N.const)
    ((height (n+1)).lift ((Reduction.top n).extend a)))

theorem lower_invertible : IsIso (lowerMap a) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro x
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro k
  let H := Reduction.top n
  let d := height (n+1)
  let q := Reduction.restricted (Reduction.inclusion n) N
  let y := x.unop
  have z := (thetaBasis n).included y
  have i : Function.Bijective (@q.to.app y) :=
    ⟨Function.LeftInverse.injective (fun s => q.left s),fun s => ⟨_,q.right s⟩⟩
  have j : Function.Bijective (@((d.lift (H.extend a)).val (H.i.obj y)).app k.unop.len) :=
    ⟨d.lift_one _ z _,d.lift_onto _ z _⟩
  exact (CategoryTheory.isIso_iff_bijective _).mpr (j.comp i)

def below : simplicial N.const ≅ res (Reduction.top n).i ⋙ apex a :=
  letI := lower_invertible a
  asIso (lowerMap a) ≪≫ Functor.isoWhiskerLeft _ (comparison a)

theorem below_ambient :
    (below a).hom ≫ (res (Reduction.top n).i).whiskerLeft (P a).ambient = transform a := by
  let H := Reduction.top n
  have eq : (comparison a).hom ≫ (P a).ambient = transform (assignedMap a) :=
    identify_ambient (thetaBasis n) (Reduction.inclusion n) a
  change (lowerMap a ≫ (res H.i).whiskerLeft (comparison a).hom) ≫
    (res H.i).whiskerLeft (P a).ambient = _
  rw [Category.assoc,← Functor.whiskerLeft_comp,eq]
  refine Eq.trans ?_ (congrArg transform (H.restrict_extend a))
  exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem below_classes :
    (below a).hom ≫ (res (Reduction.top n).i).whiskerLeft (quotient (apex a)) =
      transform (lower a).to.const := by
  apply NatTrans.ext
  funext x
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro t
  let H := Reduction.top n
  let y := H.i.obj x.unop
  let u := (H.restrict (F := N.const) ((height (n+1)).lift (H.extend a))).val x.unop
  let f := extract ((comparison a).hom.app (op y))
  let j := Pasting.Arrow.pick (n := k.unop.len) 0
  have e := (u.thenMap f).natural j t
  have w := u.natural (Pasting.Arrow.pick (n := 0) 0) t
  exact congrArg (fun v => SSet.π₀.mk (X := (apex a).obj (op y)) v)
    (e.symm.trans (congrArg f.app w))

end
end WeakUnits.Geometry.Sites.Skeleton.Prescribed
