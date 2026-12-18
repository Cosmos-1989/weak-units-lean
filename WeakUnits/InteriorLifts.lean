module
public import WeakUnits.AttachingCodes

@[expose] public section

/-! # Compatibility of lifts under arbitrary restrictions over the same principal arrow -/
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

theorem common (f : (theta n).hom a b) (s : K.obj b)
    (d : total (X := L) (u.map.app s) = q.val)
    (h : total (X := L) (L.res f (u.map.app s)) = q.val) :
    total (X := K) (K.res f s) = total (X := K) s := by
  obtain ⟨y,g,t,v,w,e⟩ := decompose (S := Support.thetaSystem n) (X := L) (u.map.app s)
  have l := active_of_split (Support.thetaSystem n) v
  rw [← e] at d h
  have eq := (total_active (X := L) t l).symm.trans d
  have fresh : W.principal.over q.val t := ⟨fun k => q.property (eq ▸ B.stable _ k),eq⟩
  obtain ⟨p,o,_⟩ := u.lift (total (X := K) s) t
    (eq.trans (d.symm.trans ((congrArg (total (X := L)) e).trans (u.map.natural _ _).symm)))
  have j := u.lift (total (X := K) s) (u.map.app s) (u.map.natural _ _).symm
  have m : K.res g p = s := j.eq ⟨(total_active (X := K) p l).trans o.1,
    (u.map.natural _ _).trans ((congrArg _ o.2).trans e)⟩ ⟨rfl,rfl⟩
  rw [L.comp] at h
  have k : (Support.thetaSystem n).active ((theta n).mul f g) := by
    apply Classical.byContradiction
    intro a
    have y := (W.principal.boundary _ fresh w _).mpr a
    have u' : W.principal.over q.val (L.res ((theta n).mul f g) t) :=
      ⟨fun d => q.property (h ▸ B.stable _ d),h⟩
    exact (W.principal.fresh _).mpr u' y
  exact (congrArg (fun x => total (X := K) (K.res f x)) m.symm).trans
    ((congrArg (total (X := K)) (K.comp _ _ _)).trans ((total_active (X := K) p k).trans o.1))

def assign (z : Key A) (e : u.code z = q) : Unfold.Assignment (old W q) K where
  val t h := (u.operation t h z e).choose
  law := by
    intro x y f s t h k m
    let b := (u.operation s h z e).choose
    have a := (u.operation s h z e).choose_spec.1
    have r : L.res f (u.map.app b) = t.val := (congrArg _ a.2).trans (congrArg Subtype.val m)
    refine (u.operation t k z e).choose_spec.2 _ ⟨?_,(u.map.natural _ _).trans r⟩
    exact (u.common (q := q) f b
      ((congrArg (total (X := L)) a.2).trans ((W.principal.fresh _).mp h).2)
      ((congrArg (total (X := L)) r).trans ((W.principal.fresh _).mp k).2)).trans a.1

def cell (z : Key A) (e : u.code z = q) : NatMap ((shapes W).obj q) K :=
  (u.assign z e).map
end Over
end
end Erasure
end WeakUnits.Theta
