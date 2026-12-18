module
public import WeakUnits.FreshAssignment
public import WeakUnits.RefinementInduction

@[expose] public section

/-! # Weighted attaching shapes, occurrences and chosen fillers -/
namespace WeakUnits.Theta
open Site
namespace Cellular
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

variable {I : Type} {T V : SetPre C}

structure Shapes (C : Cat) (I : Type) where
  obj : I → SetPre C
  rim : ∀ i, Part (obj i)
  rank : I → Weight

variable {P : Shapes C I}

structure Fillers (P : Shapes C I) (T : SetPre C) where
  extend : ∀ i, Label (P.rim i) T → NatMap (P.obj i) T
  agrees : ∀ i (a : Label (P.rim i) T) {x} (s : (P.obj i).obj x) h,
    (extend i a).app s = a.val s h

def Preserves (U : Fillers P T) (V : Fillers P L) (p : NatMap T L) :=
  ∀ i a, (U.extend i a).seq p = V.extend i (a.post p)

structure Layers (A : Part K) (P : Shapes C I) where
  has : ∀ i, NatMap (P.obj i) K → Prop
  cover : ∀ {x} (s : K.obj x), ¬ A.has s →
    ∃ i, ∃ p, has i p ∧ ∃ t : (P.obj i).obj x, ¬ (P.rim i).has t ∧ p.app t = s
  disjoint : ∀ {x i p}, has i p → ∀ t : (P.obj i).obj x, ¬ (P.rim i).has t → ¬ A.has (p.app t)
  separate : ∀ {x i j p q}, has i p → has j q → ∀ (s : (P.obj i).obj x) (t : (P.obj j).obj x),
    ¬ (P.rim i).has s → ¬ (P.rim j).has t → p.app s = q.app t → i = j ∧ HEq p q ∧ HEq s t
  lower : ∀ {x i j p q}, has i p → has j q → ∀ (s : (P.obj i).obj x) (t : (P.obj j).obj x),
    (P.rim i).has s → ¬ (P.rim j).has t → p.app s = q.app t → (P.rank j).lt (P.rank i)

/-- The graph of the specified extension. A derivation uses a filler
only for the interior of a cell and records every boundary value. -/
inductive Assigned (R : Layers A P) (U : Fillers P T) (a : Label A T) : ∀ {x}, K.obj x → T.obj x → Prop
  | old {x : C.Obj} (s : K.obj x) (h : A.has s) : Assigned R U a s (a.val s h)
  | place {i p} (h : R.has i p) (b : Label (P.rim i) T)
      (uses : ∀ {y} (t : (P.obj i).obj y) k, Assigned R U a (p.app t) (b.val t k))
      {x : C.Obj} (s : (P.obj i).obj x) (v : ¬ (P.rim i).has s) :
      Assigned R U a (p.app s) ((U.extend i b).app s)
end Cellular
end WeakUnits.Theta
