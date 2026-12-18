module
public import WeakUnits.TotalLifts
public import WeakUnits.ConicalCovering

@[expose] public section

/-! # The map on proper nondegenerate presentations under relabelling -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

open Collapse
variable {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {a b : (theta n).Obj} {r : K.obj (topGlobe n).obj}


namespace Reduced
open CutMaps (Thin)
variable (d : Reduced p)

abbrev Obj (K : SetPre (theta n)) (r : K.obj (topGlobe n).obj) :=
  {a : Fibre K r // a.Proper}

def send (a : Fibre K r) : Fibre L (p.app r) :=
  ⟨a.shape,p.app a.label,d _ a.nd,(p.natural _ _).symm.trans (congrArg _ a.over)⟩

def map (r : K.obj (topGlobe n).obj) : CutMaps.Map (Fibre.proper K r) (Fibre.proper L (p.app r)) where
  app a := ⟨d.send a.val,a.property⟩
  mono := by
    rintro u v ⟨f,h,k⟩
    exact ⟨f,h,(p.natural _ _).symm.trans (congrArg _ k)⟩

abbrev Arrow (a : Obj K r) (b : Obj L (p.app r)) (f : (theta n).hom a.val.shape b.val.shape) :=
  (Support.thetaSystem n).active f ∧ L.res f b.val.label = p.app a.val.label

def Up (_d : Reduced p) (r : K.obj (topGlobe n).obj) :=
  ∀ (a : Obj K r) (b : Obj L (p.app r)) (f : (theta n).hom a.val.shape b.val.shape),
    Arrow (p := p) a b f → Lifts p f a.val.label b.val.label

theorem up (h : Up d r) (a : Obj K r) (b : Obj L (p.app r))
    (u : (d.send a.val).Refines b.val) :
    ∃ c : Obj K r, (d.map r).app c = b ∧ a.val.Refines c.val := by
  obtain ⟨f,t,e⟩ := u
  obtain ⟨s,⟨w,k⟩,_⟩ := h a b f ⟨t,e⟩
  have z : Nondegenerate (Support.thetaSystem n) K s :=
    reflects (p := p) (by rw [k]; exact b.val.nd)
  have l : total (X := K) s = r :=
    (total_active (X := K) s t).symm.trans ((congrArg (total (X := K)) w).trans a.val.over)
  exact ⟨⟨⟨_,s,z,l⟩,b.property⟩,Subtype.ext (Fibre.ext (congrArg (Sigma.mk _) k)),f,t,w⟩

theorem down (a : Obj K r) (b : Obj L (p.app r)) (u : b.val.Refines (d.send a.val)) :
    ∃ c : Obj K r, (d.map r).app c = b ∧ c.val.Refines a.val := by
  obtain ⟨f,t,e⟩ := u
  have k : p.app (K.res f a.val.label) = b.val.label := (p.natural _ _).trans e
  have z : Nondegenerate (Support.thetaSystem n) K (K.res f a.val.label) :=
    reflects (p := p) (by rw [k]; exact b.val.nd)
  have l := (total_active (X := K) a.val.label t).trans a.val.over
  exact ⟨⟨⟨_,_,z,l⟩,b.property⟩,Subtype.ext (Fibre.ext (congrArg (Sigma.mk _) k)),f,t,rfl⟩
end Reduced
end Expansion
end WeakUnits.Theta
