module
public import WeakUnits.ActiveFibre
public import WeakUnits.SiteIso

@[expose] public section

/-! # Changing the free presentation without changing the shape or any active arrow -/

namespace WeakUnits.Theta
open Site Collapse CutMaps
noncomputable section
variable {n : Nat} {N M : SetPre (theta n)} {r : N.obj (topGlobe n).obj}
    {s : M.obj (topGlobe n).obj}

namespace Fibre
variable (e : SetIso N M) (h : e.to.app r = s)

include h in
theorem invert : e.inv.app s = r :=
  (congrArg e.inv.app h.symm).trans (e.left _)

theorem commutes {x y} (f : (theta n).hom x y) (a : N.obj x) (b : N.obj y) :
    M.res f (e.to.app b) = e.to.app a ↔ N.res f b = a := by
  rw [← e.to.natural]
  exact ⟨fun u => (e.left _).symm.trans ((congrArg e.inv.app u).trans (e.left _)),
    congrArg e.to.app⟩

theorem nd_image {x} (a : N.obj x) (d : Nondegenerate (Support.thetaSystem n) N a) :
    Nondegenerate (Support.thetaSystem n) M (e.to.app a) := by
  intro y p l b u
  exact d p l (e.inv.app b) ((e.inv.natural p b).symm.trans
    ((congrArg e.inv.app u).trans (e.left a)))

def image (h : e.to.app r = s) (p : Fibre N r) : Fibre M s where
  shape := p.shape
  label := e.to.app p.label
  nd := nd_image e _ p.nd
  over := (e.to.natural _ _).symm.trans ((congrArg e.to.app p.over).trans h)

include h

theorem restore (p : Fibre N r) : image e.symm (invert e h) (image e h p) = p :=
  ext (congrArg (Sigma.mk p.shape) (e.left p.label))

theorem recover (q : Fibre M s) : image e h (image e.symm (invert e h) q) = q :=
  ext (congrArg (Sigma.mk q.shape) (e.right q.label))

theorem respects (p q : Fibre N r) :
    p.Refines q ↔ (image e h p).Refines (image e h q) := by
  constructor
  · rintro ⟨f,u,l⟩
    exact ⟨f,u,(commutes e f _ _).mpr l⟩
  rintro ⟨f,u,l⟩
  exact ⟨f,u,(commutes e f _ _).mp l⟩

def exchange (h : e.to.app r = s) : OrderIso (all N r) (all M s) where
  to := image e h
  reflect := respects e h
  inj := fun {p q} a => (restore e h p).symm.trans
    ((congrArg (image e.symm (invert e h)) a).trans (restore e h q))
  onto q := ⟨_,recover e h q⟩

def exchangeProper (h : e.to.app r = s) : OrderIso (proper N r) (proper M s) where
  to p := ⟨image e h p.val,p.property⟩
  reflect p q := respects e h p.val q.val
  inj := fun {_ _} a => Subtype.ext ((exchange e h).inj (congrArg Subtype.val a))
  onto q := ⟨⟨image e.symm (invert e h) q.val,q.property⟩,Subtype.ext (recover e h q.val)⟩

theorem rigidity (k : Rigid M s) : Rigid N r := by
  intro p q f g a b u v
  exact k (image e h p) (image e h q) f g a b
    ((commutes e f _ _).mpr u) ((commutes e g _ _).mpr v)

end Fibre

end
end WeakUnits.Theta
