module
public import WeakUnits.MoreWeakEquivalences

@[expose] public section

/-! # Transport of both natural zigzags after enlarging the weak equivalences -/
namespace WeakUnits.Theta.Direct.Grid
open Ordinary (Relative RelFun Change Zigzag)
noncomputable section
variable {C D : Relative.{1,0}}

namespace Enlargement
variable (P : Enlargement C) (Q : Enlargement D)
variable {F G : RelFun C D}

theorem through (p : Zigzag F G) (r : Preserves P Q F) (s : Preserves P Q G) :
    Zigzag (lift P Q F r) (lift P Q G s) := by
  induction p with
  | refl => exact .refl _
  | step c => exact .step ⟨c.val,fun x => Q.contains (c.weak x),fun f => c.natural f⟩
  | rev _ t => exact .rev (t s r)
  | join e _ t u =>
    exact .join (t r (follows P Q e r)) (u (follows P Q e r) s)

variable {R : RelFun D C} (g : Global F R)
  (w : ∀ {a b} (f : C.Hom a b), Q.test (F.map f) ↔ P.test f)

include w in
theorem direct : Preserves P Q F := fun f => (w f).mpr

include g w in
theorem backwards {a b} (f : D.Hom a b) : P.test (R.map f) ↔ Q.test f :=
  (w (R.map f)).symm.trans (Q.along g.counit f).symm

include g w in
theorem reverse : Preserves Q P R := fun f => (backwards P Q g w f).mpr

include g w in
theorem transfer :
    Global (lift P Q F (direct P Q w)) (lift Q P R (reverse P Q g w)) where
  detects := w
  reflects f := backwards P Q g w f
  unit := through P P g.unit (fun _ h => h)
    (fun f h => (P.along g.unit f).mp h)
  counit := through Q Q g.counit (fun _ h => h)
    (fun f h => (Q.along g.counit f).mp h)

end Enlargement

end
end WeakUnits.Theta.Direct.Grid
