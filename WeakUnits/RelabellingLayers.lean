module
public import WeakUnits.LabeledCells

@[expose] public section

/-! # A cellular filtration by the shapes of unlabelled arrows -/
namespace WeakUnits.Theta
open Site
namespace Erasure

open Collapse
variable {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {a b : (theta n).Obj} {r : K.obj (topGlobe n).obj}


noncomputable section
open Expansion (Cartesian OnTotal)
open Cellular (Shapes Layers)
variable {A : Part K} {B : Part L}

namespace Over
variable {W : Weights B} (u : Over A W) {q : Key B}

theorem disjoint (z : Key A) (e : u.code z = q) (s : ((shapes W).obj q).obj a)
    (h : ¬ ((shapes W).rim q).has s) : ¬ A.has ((u.cell z e).app s) :=
  fun v => z.property ((u.interior_total z e s h) ▸ A.stable _ v)

theorem lower {q' : Key B} (z y : Key A) (e : u.code z = q) (d : u.code y = q')
    (s : ((shapes W).obj q).obj a) (t : ((shapes W).obj q').obj a)
    (h : ((shapes W).rim q).has s) (k : ¬ ((shapes W).rim q').has t)
    (v : (u.cell z e).app s = (u.cell y d).app t) : (W.count q'.val).lt (W.count q.val) := by
  let p := (Unfold.forget (old W q)).app s
  have ht : (old W q).has p := h
  have w : u.map.app ((u.cell y d).app t) = p.val := (congrArg _ v.symm).trans (u.projects z e s)
  have m : ¬ B.has p.val := fun a => u.disjoint y d t k ((u.domain _).mp (w.symm ▸ a))
  have r : total (X := L) p.val = q'.val :=
    (congrArg _ w.symm).trans ((u.map.natural _ _).symm.trans
      ((congrArg _ (u.interior_total y d t k)).trans (congrArg Subtype.val d)))
  have f : (W.count (total (X := L) p.val)).lt (W.count q.val) := ht.resolve_left m
  rw [r] at f
  exact f

def layers : Layers A (shapes W) where
  has i p := ∃ z e, p = u.cell z (q := i) e
  cover := by
    intro x s h
    obtain ⟨z,t,p,rfl⟩ := u.covered s h
    exact ⟨_,_,⟨z,rfl,rfl⟩,t,p,rfl⟩
  disjoint := by
    rintro _ _ _ ⟨z,e,rfl⟩ t h
    exact u.disjoint z e t h
  separate := by
    rintro x _ _ _ _ ⟨z,rfl,rfl⟩ ⟨y,rfl,rfl⟩ s t h k v
    have r : z = y := Subtype.ext ((u.interior_total z rfl s h).symm.trans
      ((congrArg (total (X := K)) v).trans (u.interior_total y rfl t k)))
    subst y
    refine ⟨rfl,HEq.rfl,heq_of_eq (Unfold.inj (A := old W (u.code z)) k (Subtype.ext ?_))⟩
    exact (u.projects z rfl s).symm.trans ((congrArg _ v).trans (u.projects z rfl t))
  lower := by
    rintro _ _ _ _ _ ⟨z,e,rfl⟩ ⟨y,d,rfl⟩ s t h k v
    exact u.lower z y e d s t h k v
end Over
end
end Erasure
end WeakUnits.Theta
