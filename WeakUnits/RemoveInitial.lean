module
public import WeakUnits.ActiveFibre
public import WeakUnits.NerveGrade

@[expose] public section

/-! # Removing the initial presentation is intrinsic -/
namespace WeakUnits.CutMaps
open Join
variable {X Y : Thin}

def Thin.First (X : Thin) (x) := ∀ y, X.le x y
def Thin.rest (X : Thin) := sub X (fun x => ¬ X.First x)

theorem Thin.different {x y} (h : X.First x) (k : ¬ X.First y) : ¬ X.le y x :=
  fun a => k fun z => X.trans a (h z)

theorem Thin.rest_finite (h : FiniteOrder X) : FiniteOrder X.rest :=
  ⟨fun _ _ a b => Subtype.ext (h.antisymm _ _ a b),
    Listed.embed h.finite (fun t => t.val) (fun _ _ => Subtype.ext)⟩

theorem Thin.first_iff {x} (h : FiniteOrder X) (f : X.First x) (y) :
    X.First y ↔ y = x := ⟨fun t => h.antisymm _ _ (t x) (f y),fun e => e.symm ▸ f⟩

namespace OrderIso
variable (F : OrderIso X Y)

include F in
theorem finite (h : FiniteOrder Y) : FiniteOrder X :=
  ⟨fun _ _ a b => F.inj (h.antisymm _ _ (F.forward.mono a) (F.forward.mono b)),
    Listed.embed h.finite F.to (fun _ _ e => F.inj e)⟩

include F in
theorem conical (h : Conical Y) : Conical X :=
  conical_retract F.forward F.backward F.left h

theorem first (x) : X.First x ↔ Y.First (F.to x) := by
  constructor
  · intro h y
    obtain ⟨a,rfl⟩ := F.onto y
    exact F.forward.mono (h a)
  exact fun h a => (F.reflect _ _).mpr (h _)

def subIso (P : X.Obj → Prop) (Q : Y.Obj → Prop) (h : ∀ x, P x ↔ Q (F.to x)) :
    OrderIso (sub X P) (sub Y Q) where
  to x := ⟨F.to x.val,(h _).mp x.property⟩
  reflect x y := F.reflect x.val y.val
  inj := fun {_ _} e => Subtype.ext (F.inj (congrArg Subtype.val e))
  onto := by
    rintro ⟨y,g⟩
    obtain ⟨x,rfl⟩ := F.onto y
    exact ⟨⟨x,(h _).mpr g⟩,rfl⟩

def rest : OrderIso X.rest Y.rest :=
  F.subIso _ _ fun x => not_congr (F.first x)

end OrderIso
end WeakUnits.CutMaps

namespace WeakUnits.Theta
open Site Collapse CutMaps Join
variable {n : Nat} {N : SetPre (theta n)} {r : N.obj (topGlobe n).obj}

theorem total_self (r : N.obj (topGlobe n).obj) : total (X := N) r = r := by
  unfold total
  rw [thetaGlobeActiveEq n (topGlobe n).globe ((topGlobe n).active _) ((Support.thetaSystem n).active_id _)]
  exact N.ident _

namespace Fibre
variable (h : Nondegenerate (Support.thetaSystem n) N r)

noncomputable def point (h : Nondegenerate (Support.thetaSystem n) N r) : Fibre N r :=
  ⟨_,r,h,total_self (N := N) _⟩

theorem initial : (all N r).First (point h) :=
  fun p => ⟨_,(topGlobe n).active _,(p : Fibre N r).over⟩

theorem sole (p : Fibre N r) : (Support.thetaSystem n).globe p.shape ↔ p = point h := by
  constructor
  · intro g
    obtain ⟨e,u⟩ := total_globe g (topGlobe n).globe p.nd h (p.over.trans (total_self _).symm)
    exact ext (Sigma.ext e u)
  rintro rfl
  exact (topGlobe n).globe

def puncture (h : Nondegenerate (Support.thetaSystem n) N r) (ord : FiniteOrder (all N r)) :
    OrderIso (proper N r) (all N r).rest :=
  (OrderIso.refl (all N r)).subIso (fun p => (p : Fibre N r).Proper) _
    (fun p => not_congr ((sole h p).trans (Thin.first_iff ord (initial h) p).symm))

end Fibre
end WeakUnits.Theta
