module
public import WeakUnits.AdjoiningClosure

@[expose] public section

/-! # Transport of a free adjoining and existence of a strict realization -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace ChangeModel
variable {w : (theta n).Obj} {I : Type} {L L' H H' : SetPre (theta n)}
    {d : GlobeFaces (Support.thetaSystem n) z w} {l : NatMap L H}
    {t : I → H.obj w} {a : I → Bool → L.obj z}

theorem domain (e : SetIso L' L) (f : GlobularTest.Free d l t a) :
    GlobularTest.Free d (e.to.seq l) t (fun i u => e.inv.app (a i u)) := by
  refine ⟨f.strict,fun i u => (f.sides i u).trans (congrArg l.app (e.right _)).symm,?_⟩
  intro K k p b side
  obtain ⟨q,g,w,one⟩ := f.universal k (e.inv.seq p) b side
  refine ⟨q,fun s => (g _).trans (congrArg p.app (e.left s)),w,?_⟩
  intro r eq h
  exact one r (fun s => (congrArg (fun x => r.app (l.app x)) (e.right s).symm).trans
    (eq (e.inv.app s))) h

theorem target (e : SetIso H H') (f : GlobularTest.Free d l t a) :
    GlobularTest.Free d (l.seq e.to) (fun i => e.to.app (t i)) a := by
  refine ⟨GlobularTest.strict_iff.mpr (fun x =>
    ((GlobularTest.strict_iff.mp f.strict) x).transfer e),
    fun i u => (e.to.natural _ _).symm.trans (congrArg e.to.app (f.sides i u)),?_⟩
  intro K k p b side
  obtain ⟨q,g,w,one⟩ := f.universal k p b side
  refine ⟨e.inv.seq q,fun s => (congrArg q.app (e.left _)).trans (g s),
    fun i => (congrArg q.app (e.left _)).trans (w i),?_⟩
  intro r eq h
  have v := one (e.to.seq r) eq h
  exact NatMap.ext fun s => (congrArg r.app (e.right s)).symm.trans
    (congrArg (fun m => NatMap.app m (e.inv.app s)) v)

end ChangeModel

namespace Tests
variable {P : Tests V n} {w : (theta n).Obj} {I : Type} {K : SetPre (theta n)}
    {d : GlobeFaces (Support.thetaSystem n) z w} {j : NatMap (P.nerve X) K}
    {t : I → K.obj w} {a : I → Bool → V.Hom (P.shape z) X}

theorem ForFaces.realize (h : P.ForFaces z w) (k : GlobularTest.Free d j t a) :
    ∃ Y, ∃ l : V.Hom X Y, ∃ e : SetIso K (P.nerve Y), j.seq e.to = P.map l ∧
      P.Adjoins d l (fun i => e.to.app (t i)) a := by
  obtain ⟨Y,⟨e⟩⟩ := h.closed k
  obtain ⟨l,m⟩ := h.full (j.seq e.to)
  have w := ChangeModel.target e k
  rw [← m] at w
  exact ⟨Y,l,e,m.symm,adjoins_of_free h w⟩

end Tests

end
end WeakUnits.StrictTower
