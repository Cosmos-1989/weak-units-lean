module
public import WeakUnits.ReducedRestriction
public import WeakUnits.ThetaCollapseMaps

@[expose] public section

/-! # Unique collapse, preserving principal arrows and the entire factorization -/

namespace WeakUnits.Theta
open Site Collapse
noncomputable section
namespace Dimension
variable {n : Nat} {X Y : SetPre (theta n)} {x y z : (theta n).Obj}

theorem representable (z : (theta n).Obj) : Effective (yo z) := by
  intro y f u x g v
  apply of_stabilizers
  intro t k
  apply (thetaClosed n).stabilizer v
  apply Collapse.mono (thetaClosed n) (thetaMaps n) u
  exact ((theta n).assoc t g f).trans k

/-- Both the generating globes and all their composites preserve
dimension. Every factorization through another such presentation
recovers the very same split epimorphism. -/
def Classification (X : SetPre (theta n)) :=
  ∀ {x} (a : X.obj x), ∃ (y : (theta n).Obj) (p : (theta n).hom x y) (b : X.obj y),
    Split p ∧ OnGenerators X b ∧ OnArrows X b ∧ X.res p b = a ∧
    total (X := X) b = total (X := X) a ∧
    (∀ {w} (q : (theta n).hom x w) (c : X.obj w), Split q → OnGenerators X c →
      X.res q c = a → y = w ∧ HEq p q ∧ HEq b c) ∧
    ∀ {z} (c : X.obj z) (f : (theta n).hom x z), OnGenerators X c → X.res f c = a →
      ∃ d : (theta n).hom y z, (theta n).mul p d = f ∧ X.res d c = b ∧
        OnGenerators (yo z) d ∧ OnArrows (yo z) d ∧
        ∀ {w} (q : (theta n).hom x w) (e : (theta n).hom w z), Split q →
          OnGenerators (yo z) e → (theta n).mul q e = f → y = w ∧ HEq p q ∧ HEq d e

theorem Effective.classification (h : Effective X) : Classification X := by
  intro x a
  obtain ⟨y,p,b,u,v,e,k⟩ := h.reduce a
  refine ⟨y,p,b,u,v,(h.composites _).mp v,e,?_,k,?_⟩
  · rw [← e]
    exact (total_active b (active_of_split _ u)).symm
  intro z c f w j
  obtain ⟨d,l,r⟩ := h.same w u v f (j.trans e.symm)
  have m : Nondegenerate (Support.thetaSystem n) (yo z) d :=
    factor_nd (on_generators v) r
  have dg : OnGenerators (yo z) d := (Effective.check (representable z) d).mpr m
  refine ⟨d,l,r,dg,(Effective.composites (representable z) _).mp dg,?_⟩
  intro t q a hq ha i
  exact (thetaClosed n).unique u hq m (on_generators ha) (l.trans i.symm)

theorem Effective.preserved {a : X.obj z} (h : Effective X)
    {f : (theta n).hom x z} {b : X.obj x}
    (e : X.res f a = b) (k : OnGenerators X b) :
    OnGenerators (yo z) f ∧ ∀ t : (theta n).hom y x,
      (Support.thetaSystem n).active f →
      (((Support.thetaSystem n).proper z).has ((theta n).mul t f) ↔
        ((Support.thetaSystem n).proper x).has t) := by
  have v : Nondegenerate (Support.thetaSystem n) X b := (h.check b).mp k
  exact ⟨(Effective.check (representable z) _).mpr (factor_nd v e),
    fun t u => transition (thetaClosed n) (thetaMaps n) v e u t⟩

end Dimension
end
end WeakUnits.Theta
