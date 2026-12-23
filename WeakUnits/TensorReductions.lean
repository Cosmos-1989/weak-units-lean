module
public import WeakUnits.StrictSemimonoidal

@[expose] public section

/-! # Strictly associative composition of reductions -/
namespace WeakUnits.Ordinary
universe u v
noncomputable section


namespace Tensor
variable {C : Category.{u,v}} (T : Tensor C)
  {a b c d e f g : C.Obj}

/-- A reduction of the action of an object on a fixed right factor. -/
structure Reduction (e : C.Obj) where
  base : C.Obj
  norm : Iso C (T.obj base e) e

namespace Reduction
variable {T} {e : C.Obj} (x y z : T.Reduction e)

def prod : T.Reduction e where
  base := T.obj x.base y.base
  norm := castIso (T.assoc x.base y.base e) ((y.norm.map (T.left x.base)).trans x.norm)

theorem prod_to :
    HEq (x.prod y).norm.to (C.mul (T.map (C.one x.base) y.norm.to) x.norm.to) :=
  castIso_to (T.assoc x.base y.base e) ((y.norm.map (T.left x.base)).trans x.norm)

theorem ext (h : x.base = y.base) (k : HEq x.norm.to y.norm.to) : x = y := by
  have m : HEq x.norm y.norm := iso_ext (congrArg (fun a => T.obj a e) h) k
  cases x
  cases y
  cases h
  cases m
  rfl

theorem combine {T : Tensor C} {a b c : C.Obj} (p : C.Hom (T.obj c e) e)
    (q : C.Hom (T.obj b e) e) (r : C.Hom (T.obj a e) e) :
    ∀ s : C.Hom (T.obj (T.obj a b) e) e,
    HEq s (C.mul (T.map (C.one a) q) r) →
    HEq (C.mul (T.map (C.one (T.obj a b)) p) s)
      (C.mul (T.map (C.one a) (C.mul (T.map (C.one b) p) q)) r) := by
  intro s w
  have h := T.mul (C.one a) (C.one a) (T.map (C.one b) p) q
  rw [C.left] at h
  rw [h,C.assoc]
  rw [← T.one a b]
  exact heq_mul (T.assoc _ _ _) (T.assoc _ _ _) rfl (T.assoc_map _ _ _) w

theorem assoc : (x.prod y).prod z = x.prod (y.prod z) := by
  apply ext _ _ (T.assoc _ _ _)
  refine ((x.prod y).prod_to z).trans ?_
  refine HEq.trans (combine (T := T) z.norm.to y.norm.to x.norm.to _ (x.prod_to y)) ?_
  refine HEq.trans ?_ (x.prod_to (y.prod z)).symm
  exact heq_mul (congrArg (T.obj x.base) (T.assoc y.base z.base e).symm) rfl rfl
    (T.heq_map rfl rfl (T.assoc y.base z.base e).symm rfl (HEq.refl _) (y.prod_to z).symm)
    (HEq.refl _)

end Reduction

end Tensor
end
end WeakUnits.Ordinary
