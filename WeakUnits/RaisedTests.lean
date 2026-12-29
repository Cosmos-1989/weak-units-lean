module
public import WeakUnits.SkeletonCoreflection

@[expose] public section

/-! # The nerve in one higher dimension and its full subcategory of targets -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
open DimensionChange
variable {P : Tests V n} {M : SetPre (theta n)}

/-- The factorization of all tests from strict categories through one strict nerve. -/
structure Coreflection (P : Tests V n) (M : SetPre (theta n)) where
  obj : V.Obj
  out : NatMap (P.nerve obj) M
  lift : ∀ {A} (p : NatMap (P.nerve A) M), ∃ q : NatMap (P.nerve A) (P.nerve obj), q.seq out = p
  detect : ∀ {A} {p q : NatMap (P.nerve A) (P.nerve obj)}, p.seq out = q.seq out → p = q

/-- The nerve is fully faithful, and coreflection fixes all sections at the two
shapes on which a generator and its boundary are evaluated. -/
structure ForFaces (P : Tests V n) (z w : (theta n).Obj) : Prop where
  strict : ∀ A, StrictSegal (Support.thetaSystem n) (P.nerve A)
  full : ∀ {X Y} (p : NatMap (P.nerve X) (P.nerve Y)), ∃ f, P.map f = p
  faithful : ∀ {X Y} {f g : V.Hom X Y}, P.map f = P.map g → f = g
  reflect : ∀ K, StrictSegal (Support.thetaSystem n) K →
    ∃ r : Coreflection P K, BijAt r.out z ∧ BijAt r.out w

theorem Dense.forFaces (h : P.Dense) (z w : (theta n).Obj) : P.ForFaces z w := by
  refine ⟨h.strict,h.full,h.faithful,?_⟩
  intro K k
  obtain ⟨A,⟨e⟩⟩ := h.presents K k
  let r : Coreflection P K := {
    obj := A
    out := e.inv
    lift := fun p => ⟨p.seq e.to,NatMap.ext fun _ => e.left _⟩
    detect := fun h => NatMap.ext fun s => (BijAt.iso e.symm _).1
      (congrArg (fun f => NatMap.app f s) h) }
  exact ⟨r,BijAt.iso e.symm z,BijAt.iso e.symm w⟩

variable (P)

/-- Pull a nerve back along the shape truncation. -/
def raised : Tests V (n+1) where
  shape t := P.shape ((Reduction.top n).r.obj t)
  on f := P.on ((Reduction.top n).r.map f)
  ident t := (congrArg P.on ((Reduction.top n).r.ident t)).trans (P.ident _)
  comp f g := (congrArg P.on ((Reduction.top n).r.comp f g)).trans (P.comp _ _)

variable {P}

theorem raised_faithful (h : P.Dense) {f g : V.Hom X Y}
    (e : P.raised.map f = P.raised.map g) : f = g :=
  h.faithful (Reduction.pull_injective (Reduction.inclusion n) e)

theorem raised_full (h : P.Dense) (p : NatMap (P.raised.nerve X) (P.raised.nerve Y)) :
    ∃ f, P.raised.map f = p := by
  let q : NatMap ((P.nerve X).pull (Reduction.top n).r) ((P.nerve Y).pull (Reduction.top n).r) := p
  obtain ⟨f,e⟩ := h.full (Reduction.descend (Reduction.inclusion n) q)
  exact ⟨f,(congrArg (fun m => NatMap.pull m (Reduction.top n).r) e).trans
    (Reduction.pull_descend (Reduction.inclusion n) q)⟩

end Tests
end
end WeakUnits.StrictTower
