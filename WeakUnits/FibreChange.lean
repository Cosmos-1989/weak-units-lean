module
public import WeakUnits.AmbientGlobe
public import WeakUnits.ActiveFibre
public import WeakUnits.RemoveInitial

@[expose] public section

/-! # Transport of active presentations with their proper subcategories -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
variable {n m k : Nat} {N : SetPre (theta n)} {M : SetPre (theta m)} {K : SetPre (theta k)}
  {r : N.obj (topGlobe n).obj} {s : M.obj (topGlobe m).obj} {t : K.obj (topGlobe k).obj}

structure FibreChange {n m : Nat} {N : SetPre (theta n)} {M : SetPre (theta m)}
    (r : N.obj (topGlobe n).obj) (s : M.obj (topGlobe m).obj) where
  all : OrderIso (Fibre.all N r) (Fibre.all M s)
  restrict : ∀ p : Fibre N r, p.Proper ↔ (show Fibre M s from all.to p).Proper
  rigid : Fibre.Rigid N r → Fibre.Rigid M s

namespace FibreChange
variable (f : FibreChange (N := N) (M := M) r s)

def proper : OrderIso (Fibre.proper N r) (Fibre.proper M s) :=
  f.all.subIso Fibre.Proper Fibre.Proper f.restrict

def trans (g : FibreChange (N := M) (M := K) s t) : FibreChange (N := N) (M := K) r t where
  all := f.all.trans g.all
  restrict p := (f.restrict p).trans (g.restrict (f.all.to p))
  rigid h := g.rigid (f.rigid h)

end FibreChange

theorem Fibre.label_heq {p q : Fibre N r} (e : p = q) : HEq p.label q.label := by
  cases e
  rfl

end
end WeakUnits.Theta
