module
public import WeakUnits.SuspendedCharts

@[expose] public section

/-! # Inheritance of the relative lifting tests under suspension -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap Sub KanFibration)
variable {Z : Simp} {U V₁ : Sub K} {i : Pasting.Below U V₁}

variable {X : Pre (wreath C)} {A : Boundary (restrict W.step X) Z} {S : Support C}
    {R : Shape C} {J : Columns R}

theorem endpoint_natural (A : Boundary (restrict W.step X) Z) {f : C.hom x y}
    (t : (X.obj (susp y)).obj n) :
    (A.endpoint x).app ((X.act (up f)).app t) = (A.endpoint y).app t := by
  apply Pair.ext
  · exact (X.comp (Strings.source x) (up f) t).trans
      (congrArg (fun d => (X.act d).app t) (point_one (q := Strings.source y) rfl))
  exact (X.comp (target x) (up f) t).trans
    (congrArg (fun d => (X.act d).app t) (point_one (q := target y) rfl))

theorem Tests.next {c : Prop} (g : Tests A S.wreathSystem c) :
    Tests (X := under X) A.suspended S c := by
  refine ⟨fun f t => endpoint_natural A (f := f) t,?_⟩
  intro x B s K U V i k a p b e h w
  let q := singleChart (A := A) b p h
  have a₀ : a.post (A.proj (susp x)) = (b.post A.origin).restr i :=
    congrArg (fun z => PartialMap.post z A.origin) e
  have a₁ {y} (j : Fin (susp x).len) (f : C.hom y x) l :
      ((q.col j).val f l).restr i = a.post (X.act (edge (X := susp x) j f)) := by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [single]
    exact Label.at_eq w f l
  obtain ⟨t,u,_,v⟩ := g.charts (R := susp x) (J := fun _ => B) (fun _ => s) i (k.imp_right fun l => ⟨l.1,fun _ => l.2⟩)
    a q (b.post A.origin) a₀ (fun j _ => side_proj j b) (single_side (A := A) e) a₁
  refine ⟨t,u,PartialMap.ext fun z r => Pair.ext
    (Pasting.val_eq (v.obj 0 (Nat.zero_le _)) z r)
    (Pasting.val_eq (v.obj 1 (Nat.le_refl _)) z r),Label.ext ?_⟩
  intro y f l
  exact (congrArg (fun d => t.post (X.act d)) (single f).symm).trans (v.col (0 : Fin 1) f l)

theorem Good.next (g : Good A S.wreathSystem) :
    Good (X := under X) A.suspended S := g.tests.next.good

theorem Good.endpoints (g : Good A S.wreathSystem) (x) : KanFibration (A.endpoint x) :=
  g.next.kan x

end
end Boundary
end Positive
end WeakUnits.Theta
