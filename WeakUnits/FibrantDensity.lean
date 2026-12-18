module
public import WeakUnits.SpineParameters
public import WeakUnits.RectangularDensity

@[expose] public section

/-! # Rectangular density of every injectively fibrant Segal target on Θₙ -/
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

theorem Tests.spine_lift {c : Prop} (g : Tests A S.wreathSystem c) (R : Shape C)
    (i : Pasting.Below U V₁) (d : Vertical.Anodyne (Pasting.inside U V₁) ∨ c) :
    Pasting.Lifts (A.spine R).map i := by
  intro a b e
  let q := stripParam b
  let p := q.chart (allColumns R)
  have v : a.post (A.proj R) = (b.post (A.spans R).proj).restr i :=
    congrArg (fun t => PartialMap.post t (A.spans R).proj) e
  have r {y} (j) (f : C.hom y (R.slot j)) (k) :
      ((p.col j).val f k).restr i = a.post (X.act (edge j f)) :=
    (congrArg ((homs (power X U)).res f) (strip_col_restr b e j)).trans
      (Strip.on_edge (K := power X U) a j f).symm
  obtain ⟨t,u,m,w⟩ := g.charts (fun _ => S.full_supported _) i (d.imp_right fun l => ⟨l,fun _ => top _⟩)
    a p (b.post (A.spans R).proj) v (strip_obj b) (strip_obj_restr b e) r
  exact ⟨t,u,strip_eq b t ((q.full_iff t).mp w) m⟩

theorem Good.spinal (g : Good A S.wreathSystem) (R : Shape C) : A.Spinal R :=
  fun i => g.tests.spine_lift R i (.inr trivial)

theorem Tests.spine_fibration {c : Prop} (g : Tests A S.wreathSystem c) (R : Shape C) :
    KanFibration (A.spine R).map :=
  fun i w => g.spine_lift R i (.inl w)

theorem Good.recursive (n : Nat) {X : Pre (theta n)} {A : Boundary (restrict (site n) X) Z}
    (g : Good A (Support.thetaSystem n)) : Rect.SpinalOn n A := by
  induction n generalizing Z with
  | zero => trivial
  | succ n ih =>
    exact ⟨g.spinal,g.endpoints,ih (X := under X) (A := A.suspended) g.next⟩

theorem dense (n : Nat) {X : Pre (theta n)}
    (h : SegalFibrant (Support.thetaSystem n) X) (x : (theta n).Obj) :
    (closed (site n) X).Dense (Rect.rho n) x :=
  Rect.on_all n _ ((good h (site n)).recursive n) x

end
end Boundary
end Positive
end WeakUnits.Theta
