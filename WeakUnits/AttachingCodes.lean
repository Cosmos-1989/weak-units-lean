module
public import WeakUnits.PulledLayers

@[expose] public section

/-! # The attaching shapes indexed by arrows of a fixed unlabelled nerve -/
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


abbrev Key (B : Part L) := {b : L.obj (topGlobe n).obj // ¬ B.has b}

abbrev piece (W : Weights B) (q : Key B) := W.principal.grading.single q.val
abbrev old (W : Weights B) (q : Key B) := W.principal.grading.old q.val

def shapes (W : Weights B) : Shapes (theta n) (Key B) where
  obj q := Unfold.obj (old W q)
  rim q := Unfold.rim (old W q)
  rank q := W.count q.val

def Tested (W : Weights B) :=
  ∀ q, SegalTest ((shapes W).rim q) (full _)

structure Suitable (B : Part L) : Prop where
  rigid : ∀ q : Key B, Fibre.Rigid L q.val
  preserves : ∀ q : Key B, ∀ s : Fibre L q.val,
    Preserves (X := L) (Support.thetaSystem n) s.label
  conical : ∀ q : Key B, Join.Conical (Fibre.proper L q.val)
  finite : ∀ q : Key B, Join.FiniteOrder (Fibre.proper L q.val)

theorem Suitable.tested (s : Suitable B) (W : Weights B) : Tested W := fun q =>
  Unfold.test ((Fibre.model W q.property (s.rigid q) (s.preserves q)
    (CutMaps.OrderIso.refl _)).presentation W q.property (s.finite q)) (s.conical q)

/-- A labelling over a fixed nerve that detects the initial part
and lifts each active presentation of a specified arrow uniquely. -/
structure Over (A : Part K) (W : Weights B) where
  map : NatMap K L
  domain : ∀ {x} (t : K.obj x), B.has (map.app t) ↔ A.has t
  lift : ∀ t, OnTotal map t

namespace Over
variable {W : Weights B} (u : Over A W) {q : Key B}

def code (z : Key A) : Key B :=
  ⟨u.map.app z.val,fun h => z.property ((u.domain z.val).mp h)⟩

theorem operation (t : (piece W q).obj a) (h : ¬ (old W q).has t)
    (z : Key A) (e : u.code z = q) :
    Expansion.Lifts u.map ((topGlobe n).arrow a) z.val t.val :=
  u.lift z.val t.val (((W.principal.fresh t).mp h).2.trans (congrArg Subtype.val e.symm))

end Over
end
end Erasure
end WeakUnits.Theta
