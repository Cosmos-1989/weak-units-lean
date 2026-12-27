module
public import WeakUnits.CellDimension

@[expose] public section

/-! # Dimension preservation on the generators and on all globular composites -/

namespace WeakUnits.Theta
open Site Collapse
noncomputable section
namespace Dimension
variable {n : Nat} {X Y : SetPre (theta n)} {x y z : (theta n).Obj}

theorem inert_nd {f : (theta n).hom x y} (u : (Support.thetaSystem n).inert f) :
    Nondegenerate (Support.thetaSystem n) (yo y) f := by
  intro z p h b e
  obtain ⟨s,k⟩ := h
  change (theta n).hom z y at b
  change (theta n).mul p b = f at e
  have l : (theta n).mul p s = (theta n).unit x := by
    apply (Support.thetaSystem n).mono u
    rw [(theta n).left,← e,(theta n).assoc,← (theta n).assoc s,k,(theta n).left]
  exact (thetaClosed n).lower (f := s) ⟨p,l⟩

/-- A test only on the inert globes of the source. -/
def OnGenerators (X : SetPre (theta n)) {z} (a : X.obj z) :=
  ∀ {g} (f : (theta n).hom g z), (Support.thetaSystem n).globe g →
    (Support.thetaSystem n).inert f → degree X (X.res f a) = (Support.thetaSystem n).size g

/-- Includes arbitrary composites and iterated identities. -/
def OnArrows (X : SetPre (theta n)) {z} (a : X.obj z) :=
  ∀ {g} (f : (theta n).hom g z), (Support.thetaSystem n).globe g →
    degree X (X.res f a) = degree (yo z) f

def Effective (X : SetPre (theta n)) :=
  ∀ {x} (a : X.obj x), Nondegenerate (Support.thetaSystem n) X a →
    Preserves (X := X) (Support.thetaSystem n) a

theorem on_generators {a : X.obj z} (u : OnGenerators X a) :
    Nondegenerate (Support.thetaSystem n) X a :=
  of_globes (thetaClosed n) (thetaCells n) fun f g h => (exact_iff _).mp (u f g h)

theorem on_arrows {a : X.obj z} (h : Preserves (X := X) (Support.thetaSystem n) a)
    (f : (theta n).hom x z) : degree X (X.res f a) = degree (yo z) f := by
  obtain ⟨y,p,b,u,v,e⟩ := decompose (S := Support.thetaSystem n) (X := yo z) f
  rw [reduced (X := yo z) u v e]
  exact reduced u (h b v) ((X.comp p b a).trans (congrArg (fun d => X.res d a) e))

theorem all_iff {a : X.obj z} : OnArrows X a ↔
    Preserves (X := X) (Support.thetaSystem n) a := by
  rw [theta_preserves]
  refine ⟨fun h _ f g k => (exact_iff _).mp ((h f g).trans ((exact_iff _).mpr k)),?_⟩
  exact fun h _ f _ => on_arrows ((theta_preserves n a).mpr h) f

namespace Effective
variable (k : Effective X)
include k

theorem check (a : X.obj z) : OnGenerators X a ↔
    Nondegenerate (Support.thetaSystem n) X a :=
  ⟨on_generators,fun h _ f _ u => (exact_iff _).mpr (k a h f (inert_nd u))⟩

theorem composites (a : X.obj z) : OnGenerators X a ↔ OnArrows X a :=
  ⟨fun h => all_iff.mpr (k a (on_generators h)),fun h _ f g u =>
    (h f g).trans ((exact_iff _).mpr (inert_nd u))⟩

theorem pull (e : SetIso Y X) : Effective Y := by
  intro z a h x f u
  rw [← e.left a,← e.inv.natural]
  exact Fibre.nd_image e.symm _ (k _ (Fibre.nd_image e _ h) f u)

theorem reduce (a : X.obj z) :
    ∃ (y : (theta n).Obj) (p : (theta n).hom z y) (b : X.obj y),
      Split p ∧ OnGenerators X b ∧ X.res p b = a ∧
      ∀ {w} (q : (theta n).hom z w) (c : X.obj w), Split q → OnGenerators X c →
        X.res q c = a → y = w ∧ HEq p q ∧ HEq b c := by
  obtain ⟨y,p,b,u,v,e⟩ := decompose (S := Support.thetaSystem n) (X := X) a
  exact ⟨y,p,b,u,(k.check b).mpr v,e,fun q c l m r =>
    (thetaClosed n).unique u l v (on_generators m) (e.trans r.symm)⟩

theorem same {a : X.obj z} (v : OnGenerators X a)
    {p : (theta n).hom x y} {b : X.obj y}
    (hp : Split p) (hb : OnGenerators X b) (f : (theta n).hom x z)
    (e : X.res f a = X.res p b) :
    ∃ d, (theta n).mul p d = f ∧ X.res d a = b :=
  same_collapse (thetaClosed n) (k a (on_generators v)) hp (on_generators hb) f e

end Effective

end Dimension
end
end WeakUnits.Theta
