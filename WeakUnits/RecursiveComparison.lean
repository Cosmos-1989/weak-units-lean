module
public import WeakUnits.RecursiveHoms
public import WeakUnits.DenseSquare

@[expose] public section

/-! # Passage from a product presentation to the canonical comparison on mapping objects -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < directions} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

namespace LayerTest
variable (L : LayerTest U k)

open Outer.DK (sends onHomAt specified)
variable (b : A.Ends) {f : Transform (realize (U b.wall)) (L.target b.wall)}
    (r : (insert (U b.wall)).seq (Positive.arrow (site (n+1)) f) = L.label b.wall)

include r in
theorem vertices (x : A.X b.wall) :
    sends (C := theta n) f (atObj U x) = point (L.label b.wall) x :=
  congrArg (fun g : Mor ((extend h N).space b.wall) (restrict (site (n+1)) (L.target b.wall)) =>
    (Mor.val g (theta (n+1)).pt).app (m := 0) (String.point N x)) r

def onFixed (r : (insert (U b.wall)).seq (Positive.arrow (site (n+1)) f) = L.label b.wall) :
    Transform (realizedRoom U b) (L.homTarget b) :=
  onHomAt f (L.vertices b r b.src) (L.vertices b r b.tgt)

theorem square :
    (insert (down U b)).seq
      (Positive.arrow (site n) ((inclusion U b).thenMap (L.onFixed b r))) = L.homLabel b := by
  refine (congrArg (fun g => Mor.seq g (Positive.arrow (site n) (L.onFixed b r)))
    (inclusion_agrees U b)).trans ?_
  apply Mor.ext
  intro t m v
  exact Subtype.ext (congrArg (fun g => (Mor.val g (susp t)).app (m := m)
    (String.bead (N := N) (b := b) (x := t) v)) r)

theorem comparison_step (s : stable U L.label) : Correct U ∧ ProductCompatible U := by
  have v := Assembly.realizes _ _ s L.complete
  constructor
  · intro b
    obtain ⟨f,w,r,_⟩ := (v.1 b.wall).2
    have e : Pointwise (L.onFixed b r) :=
      (specified f (L.vertices b r b.src) (L.vertices b r b.tgt)).mp
        (((Outer.DK.criterion f (Realization.complete _) (L.complete _)).mp w).2 _ _)
    have c := Assembly.once _ _ L.inner_stable b
    have d := (Realization.pointwise_iff _ (L.inner_complete b) c.choose (L.square b r)).mpr
      c.choose_spec
    exact fun t => Pasting.HEquiv.cancel_right (e t) (d t)
  exact (Assembly.stable_comparison U L.label L.complete
    (fun i => (v.1 i).2.choose) (fun i => (v.1 i).2.choose_spec.1)
    (fun i => (v.1 i).2.choose_spec.2.1)).mpr s

end LayerTest

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
