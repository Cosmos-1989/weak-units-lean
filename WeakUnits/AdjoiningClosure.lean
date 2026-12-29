module
public import WeakUnits.StrictAdjoining

@[expose] public section

/-! # An extension on lower-dimensional generators remains in the smaller category -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
open DimensionChange
variable {P : Tests V n} {M : SetPre (theta n)}
variable {w : (theta n).Obj} {I : Type}
variable {d : GlobeFaces (Support.thetaSystem n) z w}
    {l : V.Hom X Y} {t : I → V.Hom (P.shape w) Y} {a : I → Bool → V.Hom (P.shape z) X}

variable {K : SetPre (theta n)} {j : NatMap (P.nerve X) K} {s : I → K.obj w}

/-- Freeness gives a section of the coreflection; uniqueness of
factorization gives the other composite. This prevents extra higher
cells from appearing in a free extension on the larger site. -/
theorem ForFaces.closed (h : P.ForFaces z w) (k : GlobularTest.Free d j s a) :
    ∃ T, Nonempty (SetIso K (P.nerve T)) := by
  have f := GlobularTest.free_iff.mp k
  obtain ⟨r,b,c⟩ := h.reflect K f.strict
  obtain ⟨p,e⟩ := r.lift j
  obtain ⟨g,v⟩ := r.through_generators c s
  have side (i : I) (u : Bool) : (P.nerve r.obj).res (d.face u) (g i) = p.app (a i u) := by
    apply b.1
    exact (r.out.natural _ _).trans ((congrArg (K.res _) (v i)).trans
      ((f.sides i u).trans (congrArg (fun m => NatMap.app m (a i u)) e.symm)))
  obtain ⟨q,m,t,_⟩ := f.universal (h.strict r.obj) p g side
  have sec : q.seq r.out = (SetIso.refl K).to :=
    f.ext f.strict ((congrArg (fun k => NatMap.seq k r.out) m).trans e)
      (fun i => (congrArg r.out.app (t i)).trans (v i))
  have ret : r.out.seq q = (SetIso.refl (P.nerve r.obj)).to :=
    r.detect (congrArg (fun k => r.out.seq k) sec)
  exact ⟨r.obj,⟨q,r.out,fun a => congrArg (fun m => NatMap.app m a) sec,
    fun b => congrArg (fun m => NatMap.app m b) ret⟩⟩

theorem Adjoins.unique (f : P.Adjoins d l t a)
    {u v : V.Hom Y Z} (e : V.mul l u = V.mul l v)
    (k : ∀ i, V.mul (t i) u = V.mul (t i) v) : u = v := by
  obtain ⟨q,_,_,one⟩ := f.universal (V.mul l v) (fun i => V.mul (t i) v)
    fun i b => (V.assoc _ _ _).symm.trans
      ((congrArg (fun g => V.mul g v) (f.sides i b)).trans (V.assoc _ _ _))
  exact (one u e k).trans (one v rfl (fun _ => rfl)).symm

end Tests
end
end WeakUnits.StrictTower
