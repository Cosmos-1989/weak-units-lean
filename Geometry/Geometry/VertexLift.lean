module
public import Geometry.CocycleCharts
public import WeakUnits.HornDeformation
public import WeakUnits.PullbackLoops

@[expose] public section

/-! # Lifting an arbitrary simplex with a prescribed vertex -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace Holonomy

open Pasting.Arc (atEnd Rel fibre)
variable {p : Pasting.Map X Y} {Z : Pasting.Simp} {f : Pasting.Map Z Y}

def singleVertex (i : Fin (n+1)) : Pasting.Sub (simplex n) where
  has a := ∀ j h, a.atV j h = i.val
  stable _ _ h _ _ := h _ _

theorem vertex_anodyne (i : Fin (n+1)) :
    Vertical.Anodyne (inside (singleVertex i) (Pasting.full _)) := by
  apply Pasting.Horn.cone_anodyne _ (Nat.le_of_lt_succ i.isLt)
  · intro m a t e
    constructor <;> intro j h <;> simp [Pasting.Horn.retract,Pasting.Horn.restore,e j h]
  intro m a j h
  rfl

theorem lift_at (k : KanFibration p) (s : Y.obj n) (i : Fin (n+1))
    (x : X.obj 0) (e : p.app x = Y.act (Arrow.pick i) s) :
    ∃ v : X.obj n, p.app v = s ∧ X.act (Arrow.pick i) v = x := by
  let l : PartialMap (singleVertex i) X :=
    ⟨fun _ _ => X.constant x _,fun a _ _ => (X.constant_natural x a).symm⟩
  let r : PartialMap (Pasting.full (simplex n)) Y :=
    ⟨fun a _ => Y.act a s,fun a b _ => (Y.comp a b s).symm⟩
  have h : Below (singleVertex i) (Pasting.full _) := fun _ _ => trivial
  have w : l.post p = r.restr h := by
    apply PartialMap.ext
    intro m a d
    exact (p.natural (Arrow.drop m) x).trans ((congrArg (Y.act (Arrow.drop m)) e).trans
      ((Y.comp _ _ s).trans (congrArg (fun t => Y.act t s) (Arrow.ext fun j hj => (d j hj).symm))))
  obtain ⟨v,b,c⟩ := k h (vertex_anodyne i) l r w
  refine ⟨v.val (Arrow.ident n) trivial,(val_eq c _ trivial).trans (Y.ident s),?_⟩
  exact (v.natural (Arrow.pick i) (Arrow.ident n) trivial).symm.trans
    ((val_eq b (Arrow.pick i) (fun _ _ => rfl)).trans (X.constant_zero x))

end Holonomy

end
end WeakUnits.Geometry
