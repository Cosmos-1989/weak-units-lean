module
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # Comparing translations across hom equivalences -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Translation
open Coordinates (joint base read)
variable {p : Map X A} {q : Map X B} {u : A.obj 0}

theorem joint_pre {f g : Map K (times A B)}
    (h : Homotopic f g) (a : Map A C) (b : Map B D) :
    Homotopic (joint ((f.thenMap (base A B)).thenMap a) ((f.thenMap (read A B)).thenMap b))
      (joint ((g.thenMap (base A B)).thenMap a) ((g.thenMap (read A B)).thenMap b)) :=
  h.post (joint ((base A B).thenMap a) ((read A B).thenMap b))

theorem through (e : HEquiv (joint p q)) (r : Map X B) (a : Map A C) (b : Map B D)
    (l : HEquiv b) (m : Map (times C D) D) (u : A.obj 0)
    (comm : Homotopic ((joint (p.thenMap a) (q.thenMap b)).thenMap m) (r.thenMap b))
    (id : Homotopic ((joint (hold D (a.app u)) (identity D)).thenMap m) (identity D)) :
    HEquiv ((evaluate e u).thenMap r) := by
  let f := joint (hold B u) (identity B)
  have k := joint_pre (e.choose_spec.2.pre f) a b
  have g : Homotopic
      ((evaluate e u).thenMap (joint (p.thenMap a) (q.thenMap b)))
      (joint ((hold B u).thenMap a) b) := k
  rw [hold_apply] at g
  exact HEquiv.cancel_right l (HEquiv.transport
    (((comm.pre (evaluate e u)).symm.trans ((g.post m).trans (id.pre b))).symm) l)

end Translation
end WeakUnits.Pasting
