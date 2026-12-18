module
public import WeakUnits.ProductSuspension

@[expose] public section

/-! # The source map on tuples of equivalences is a trivial fibration -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (KanFibration KanObject TrivialFibration HEquiv Sub)
variable {I : Type} {R : I → Simp} {T : I → Pre C} {A : Boundary (restrict W X) Z}
    {B : ∀ i, Boundary (restrict W (T i)) (R i)} {S : Support C}

namespace Pack

open Outer
variable {X : Pre (wreath C)} {T : I → Pre (wreath C)}
    {A : Boundary (restrict W.step X) Z}
    {B : ∀ i, Boundary (restrict W.step (T i)) (R i)}
    (p : Pack A B)

open Pasting.Degeneracy (project test_iff)


/-- The subspace detected on all projections, prior to comparing with saturation. -/
def allUnits : Sub (arr X) where
  has t := ∀ i, (one (T i)).saturation.has ((Transport.arrows (p.proj i)).app t)
  stable := by
    intro m n u t h i
    rw [(Transport.arrows (p.proj i)).natural]
    exact (one (T i)).saturation.stable u (h i)

def restrictUnit (i : I) : Map p.allUnits.toSimp (one (T i)).saturation.toSimp :=
  ⟨fun t => ⟨_,t.property i⟩,fun u t => Subtype.ext ((Transport.arrows (p.proj i)).natural u t.val)⟩

theorem trivial (d : ∀ i, Good (B i) S.wreathSystem) (c : ∀ i, Complete (B i)) :
    TrivialFibration (p.allUnits.incl.thenMap (dom X)) := by
  intro K U V j a b e
  have l (i : I) :=
    ((test_iff (d := one (T i)) (r := dom (T i)) dom_one
      ((d i).tests.source C.pt)).mp (c i).test) j (a.post (p.restrictUnit i))
      (b.post (Transport.objects (p.proj i))) (PartialMap.ext fun t w =>
        ((p.proj i).natural (Strings.source C.pt) (a.val t w).val).symm.trans
          (congrArg (Transport.objects (p.proj i)).app (Pasting.val_eq e t w)))
  let m (i : I) : PartialMap V ((T i).obj (susp C.pt)) :=
    (l i).choose.post (one (T i)).saturation.incl
  have fit (i : I) : (m i).post ((B i).proj (susp C.pt)) =
      (b.post (A.proj (pt C))).post (p.key i) :=
    PartialMap.ext fun t w => ((d i).allMaps (Strings.source C.pt) _).symm.trans
      ((congrArg ((B i).proj (pt C)).app (Pasting.val_eq (l i).choose_spec.2 t w)).trans
        (p.over i _))
  obtain ⟨r,u,h⟩ := p.sections_over (x := susp C.pt) (b.post (A.proj (pt C))) m fit
  have z {n} (t : K.obj n) (w : V.has t) : p.allUnits.has (r.val t w) := fun i =>
    (congrArg (one (T i)).saturation.has (Pasting.val_eq (h i) t w)).mpr
      ((l i).choose.val t w).property
  refine ⟨⟨fun t w => ⟨_,z t w⟩,fun v t w => Subtype.ext (r.natural v t w)⟩,
    PartialMap.ext fun t w => Subtype.ext (p.ext ?_ (fun i => ?_)),
    PartialMap.ext fun t w => p.ext ?_ (fun i => ?_)⟩
  · exact (Pasting.val_eq u t _).trans ((congrArg (A.proj (pt C)).app
      (Pasting.val_eq e t w).symm).trans (p.fixed (Strings.source C.pt) _))
  · exact (Pasting.val_eq (h i) t _).trans
      (congrArg Subtype.val (Pasting.val_eq (l i).choose_spec.1 t w))
  · exact (p.fixed (Strings.source C.pt) _).trans (Pasting.val_eq u t w)
  exact ((p.proj i).natural (Strings.source C.pt) _).trans
    ((congrArg (dom (T i)).app (Pasting.val_eq (h i) t w)).trans
      (Pasting.val_eq (l i).choose_spec.2 t w))
end Pack
end
end Boundary
end Positive
end WeakUnits.Theta
