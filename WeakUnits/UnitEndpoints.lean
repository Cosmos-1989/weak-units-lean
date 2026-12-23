module
public import WeakUnits.TruncatedUnion
public import WeakUnits.TruncatedLayers
public import WeakUnits.SaturatedFibration

@[expose] public section

/-! # Endpoint fibrations for the saturated subspace of identity arrows -/
namespace WeakUnits.Theta.Positive.Outer
open Site Strings Collapse.Wreath Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Pasting.Arc (fibre atEnd)
open Pasting.Fillers (Acyclic Level between)
open Action (atPair hom)
noncomputable section
variable {C : Cat} {n m d : Nat} {X : Pre (wreath C)}

namespace UnitPaths

open Pasting.Degeneracy (project inject)
open Pasting (val_eq)
variable {S : Support C}

abbrev src (X : Pre (wreath C)) := project (one X) (dom X)
abbrev dst (X : Pre (wreath C)) := project (one X) (cod X)
abbrev atSource (X : Pre (wreath C)) (a : (ob X).obj 0) := (fibre (src X) a).toSimp
abbrev target (X : Pre (wreath C)) (a : (ob X).obj 0) :=
  (fibre (src X) a).incl.thenMap (dst X)

theorem joint (k : SegalFibrant S.wreathSystem X) :
    KanFibration (Pasting.Coordinates.joint (dom X) (cod X)) := by
  intro K U V i w p q e
  let A := closed (Wide.all C).step X
  let u : PartialMap V A.ends :=
    ⟨fun t h => ⟨(),(q.val t h).1,(q.val t h).2,rfl,rfl⟩,
      fun f t h => Boundary.Pair.ext (A := A) (congrArg Prod.fst (q.natural f t h))
        (congrArg Prod.snd (q.natural f t h))⟩
  obtain ⟨z,l,r⟩ := (good k (Wide.all C).step).endpoints C.pt i w p u
    (PartialMap.ext fun t h => Boundary.Pair.ext (A := A) (congrArg Prod.fst (val_eq e t h))
      (congrArg Prod.snd (val_eq e t h)))
  exact ⟨z,l,PartialMap.ext fun t h => Prod.ext (congrArg Boundary.Pair.left (val_eq r t h))
    (congrArg Boundary.Pair.right (val_eq r t h))⟩

theorem source_kan (k : SegalFibrant S.wreathSystem X) : KanFibration (dom X) := by
  intro K U V i w p q e
  obtain ⟨b,j⟩ := object_kan k.injective (pt C) i w (p.post (cod X))
  let u : PartialMap V (times (ob X) (ob X)) :=
    ⟨fun t h => (q.val t h,b.val t h),fun f t h => Prod.ext (q.natural f t h) (b.natural f t h)⟩
  obtain ⟨z,l,r⟩ := joint k i w p u (PartialMap.ext fun t h =>
    Prod.ext (val_eq e t h) (val_eq j t h).symm)
  exact ⟨z,l,PartialMap.ext fun t h => congrArg Prod.fst (val_eq r t h)⟩

theorem target_kan (k : SegalFibrant S.wreathSystem X) (a : (ob X).obj 0) :
    KanFibration (target X a) := by
  have r : KanFibration (Pasting.Coordinates.joint (src X) (dst X)) :=
    Bar.Diagram.NatMap.kan_seq (Pasting.Fillers.sub_fibration
      (Pasting.ComponentsOf.saturated (one X))) (joint k)
  intro K U V i w p q e
  let u : PartialMap V (times (ob X) (ob X)) :=
    ⟨fun t h => ((ob X).constant a _,q.val t h),
      fun f t h => Prod.ext ((ob X).constant_natural a f).symm (q.natural f t h)⟩
  obtain ⟨z,d,v⟩ := r i w (p.post (fibre (src X) a).incl) u
    (PartialMap.ext fun t h => Prod.ext (p.val t h).property (val_eq e t h))
  exact ⟨⟨fun t h => ⟨z.val t h,congrArg Prod.fst (val_eq v t h)⟩,
    fun f t h => Subtype.ext (z.natural f t h)⟩,
    PartialMap.ext fun t h => Subtype.ext (val_eq d t h),
    PartialMap.ext fun t h => congrArg Prod.snd (val_eq v t h)⟩

theorem source_trivial {W : Wide C} {Z : Simp} {A : Boundary (restrict W.step X) Z}
    (k : SegalFibrant S.wreathSystem X) (u : Complete A) : TrivialFibration (src X) :=
  Pasting.Degeneracy.trivial_projection ⟨dom_one,fun _ => dom_one _,source_kan k,u.test⟩

theorem atSource_acyclic {W : Wide C} {Z : Simp} {A : Boundary (restrict W.step X) Z}
    (k : SegalFibrant S.wreathSystem X) (u : Complete A) (a : (ob X).obj 0) :
    Acyclic (atSource X a) :=
  Pasting.Fillers.acyclic_fibre (source_trivial k u) a

end UnitPaths
end
end WeakUnits.Theta.Positive.Outer
