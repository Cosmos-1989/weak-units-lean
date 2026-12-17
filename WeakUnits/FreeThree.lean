module
public import WeakUnits.EvaluateProduct

@[expose] public section

/-!
# The free three-category on the given generating data

The statement fixes the edge alphabet, with words as the one-arrows.
Its target can be any strict calculus on those words. The only data
are generator values and their prescribed boundaries. In particular
no exchange or evaluation rule on arbitrary contexts is assumed.
-/
namespace WeakUnits.Rewriting
open Cube Axis
variable {P : Rules} {Z : Three P} {M : Strict3 P.Edge}

noncomputable def raiseHom (Z : Three P) :
    Algebra.Hom (free Z.enlarged) (threeAlgebra (P := P) Z) where
  app x := (raiseArrow x).val
  src x := by
    change Cell Z.enlarged at x
    change (raiseArrow x).val.src.src = _
    rw [raise_src,Fill.src_act]; rfl
  dst x := by
    change Cell Z.enlarged at x
    change (raiseArrow x).val.src.dst = _
    rw [raise_src,Fill.dst_act]; rfl
  unit x := by
    have e := raise_old Z (Cell.id x)
    rw [old_id] at e
    exact e
  seq a b h := raise_prod (d := vertical) (Z := Z) (x := a) (y := b) h
  tensor a b := raise_prod (d := horizontal) (Z := Z) (x := a) (y := b) trivial

structure Extends3 (F : Assign3 Z M) (f : Cell3 Z → M.high.hom) : Prop where
  source : ∀ a, M.s.app (f a) = F.low.value a.src
  target : ∀ a, M.t.app (f a) = F.low.value a.dst
  unit : ∀ x, f (Cell3.id x) = M.e.app (F.low.value x)
  seq : ∀ {a b : Cell3 Z}, a.dst = b.src → f (Cell3.seq a b) = M.top (f a) (f b)
  lower : ∀ {d : Axis} {a b : Cell3 Z}, d.Fits a.src b.src →
    f (d.lower a b) = M.high.prod d (f a) (f b)
  gen : ∀ z, f (Cell3.single (atom Z z)) = F.gen z

theorem Assign3.extends_value (F : Assign3 Z M) : Extends3 F F.value where
  source := F.value_src
  target := F.value_dst
  unit := F.value_id
  seq := F.value_seq
  lower := F.value_lower
  gen z := (F.value_single _).trans (F.step_atom z)

namespace Extends3
variable {F : Assign3 Z M} {f : Cell3 Z → M.high.hom} (h : Extends3 F f)

noncomputable def hom : Algebra.Hom (threeAlgebra Z) M.high where
  app := f
  src a := (M.s.src _).symm.trans
    ((congrArg M.low.src (h.source a)).trans (F.low.extends_value.source _))
  dst a := (M.s.dst _).symm.trans
    ((congrArg M.low.dst (h.source a)).trans (F.low.extends_value.target _))
  unit x := (h.unit (Cell.id x)).trans
    ((congrArg M.e.app (F.low.extends_value.unit _)).trans (M.e.unit _))
  seq a b k := h.lower (d := vertical) (a := a) (b := b) k
  tensor a b := h.lower (hfit a b)

include h

theorem raised (x : Cell Z.enlarged) : f (raiseArrow x).val = F.bar.value x := by
  refine ((raiseHom Z).thenMap h.hom).on_boxes F.bar.hom ?_ x
  intro i
  change f (raiseArrow (Z := Z) (Cell.box Z.enlarged i)).val = F.bar.value (Cell.box _ i)
  rw [F.bar.extends_value.box]
  rcases i with (z|b)
  · rw [raise_new,h.gen]; rfl
  have a : (ordinary P Z.shape).fill.act (Cell.box P b) =
      Cell.box Z.enlarged (.inr b) := Fill.box _ _
  rw [← a,raise_old,h.unit,F.low.extends_value.box]
  rfl

theorem single (a : Action Z) : f (Cell3.single a) = F.step a := by
  rw [← eval_action,← raise_flat]
  exact h.raised _

theorem unique : f = F.value := by
  funext a
  obtain ⟨⟨x,y,l,r⟩,rfl⟩ := a.rep
  induction r with
  | nil => exact (h.unit _).trans (F.value_id _).symm
  | @cons x y a l e r ih =>
    subst x
    let p : Path3 Z := ⟨_,_,l,r⟩
    have k : (Cell3.single a).dst = (Cell3.ofPath p).src := rfl
    have t : Cell3.ofPath ⟨_,_,a::l,.cons rfl r⟩ =
        (Cell3.single a).seq (Cell3.ofPath p) := by
      rw [Cell3.single,Cell3.seq_mk _ _ rfl]
      exact Cell3.eq.mpr ⟨rfl,.refl _⟩
    rw [t,h.seq k,F.value_seq k,h.single,F.value_single]
    exact congrArg (M.top (F.step a)) ih

end Extends3

theorem free_three (F : Assign3 Z M) :
    ∃ f, Extends3 F f ∧ ∀ g, Extends3 F g → g = f :=
  ⟨F.value,F.extends_value,fun _ h => h.unique⟩

end WeakUnits.Rewriting
