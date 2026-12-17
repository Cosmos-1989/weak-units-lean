module
public import WeakUnits.EnrichedRecovery

@[expose] public section

/-! # Full faithfulness of the wreath nerve -/
namespace WeakUnits.Interval.Enriched
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath
variable {C : Cat} {A B D : Enriched C} {x y z : C.Obj} {X Y : Shape C} {m n : Nat}

namespace Recover
variable (f : NatMap A.nerve B.nerve)

theorem on_src (t : A.hom.obj x) : B.src ((onArrows f).app t) = onObjects f (A.src t) :=
  (at_src B (f.app (arrowPanel A t))).symm.trans (on_point f (arrowPanel A t) (Strings.source _)).symm

theorem on_dst (t : A.hom.obj x) : B.dst ((onArrows f).app t) = onObjects f (A.dst t) :=
  (at_dst B (f.app (arrowPanel A t))).symm.trans (on_point f (arrowPanel A t) (Strings.target _)).symm

theorem on_unit (t : A.Obj) : (onArrows f).app (A.unit (x := x) t) = B.unit (onObjects f t) :=
  (congrArg (onArrows f).app (identity_at (x := x) (objectPanel A t)).symm).trans
    ((on_single f (objectPanel A t) ((wreath C).last (susp x))).trans (identity_at _))

theorem on_mul {a b : A.hom.obj x} (h : A.dst a = A.src b) :
    (onArrows f).app (A.mul a b) = B.mul ((onArrows f).app a) ((onArrows f).app b) := by
  let p := pair h
  let g := ray (allId x 2) 0 2 (Nat.zero_le _) (Nat.le_refl _)
  exact (congrArg (onArrows f).app (two_at p).symm).trans
    ((on_single f p g).trans ((two_at (f.app p)).trans
      (both B.mul (on_col f p (0 : Fin 2)).symm (on_col f p (1 : Fin 2)).symm)))

noncomputable def recover : Functor A B :=
  ⟨onObjects f,onArrows f,on_src f,on_dst f,on_unit f,on_mul f⟩

theorem nerve : (recover f).nerve = f :=
  NatMap.ext fun p => Panel.ext (on_node f p) (on_col f p)

theorem recovered (F : Functor A B) : recover F.nerve = F := Functor.faithful (nerve _)

end Recover

theorem fully_faithful (f : NatMap A.nerve B.nerve) :
    ∃ F : Functor A B, F.nerve = f ∧ ∀ G : Functor A B, G.nerve = f → G = F :=
  ⟨_,Recover.nerve f,fun _ h => Functor.faithful (h.trans (Recover.nerve f).symm)⟩

end WeakUnits.Interval.Enriched
