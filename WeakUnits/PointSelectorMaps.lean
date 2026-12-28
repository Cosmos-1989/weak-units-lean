module
public import WeakUnits.PointResolutions

@[expose] public section

variable {width : Nat}

/-! # Assembling strict selectors on the marked point resolutions -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {f : FaceMap S T} {a : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < width} {e : A.Ends}
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)

open Theta.Positive.Selector
namespace PointModel
open Pasting (HEquiv)
open Pasting.Translation (IsPoint)

variable {A' : Layer T} {K : System A'.next (site n)} {p : Step f A A'}
    {D : FamilyOf N} {D' : FamilyOf (n := n+1) (extend h K)} {m : Map p.next N K}

def topMap {L : Layer S} {L' : Layer T} (e : Step f L L') :
    Map f (Native.constant L (site 0)) (Native.constant L' (site 0)) :=
  ⟨fun _ => e,fun _ _ _ => rfl⟩

theorem lift_preserves (u : UnitMarking D') (e : Labels.Preserves m D (down D'))
    (keep : ∀ b (x : A.X b) (v : Cells.Hom (atoms N) x x),
      IsIdentity D' (f.map b) (p.val b x) ((m.atShape (theta n).pt).val (bd x x) v)) :
    Labels.Preserves (n := n+1) (String.extendMap m h) (lift h D) D' := by
  intro b i
  refine Fin.cases ?_ (fun j => ?_) i
  · rintro _ ⟨x,v,rfl⟩
    exact (u _ _).mpr ⟨p.val b x,_,keep b x v,
      (String.bead_map (x := (theta n).pt) m v).symm⟩
  intro t ht
  obtain ⟨x,y,v,rfl⟩ := String.as_bead (N := N) (a := b) (x := (globes n).upper j) t
  exact (congrArg ((D' _).has j.succ)
    (String.bead_map (x := (globes n).upper j) m v)).mpr (e (bd x y) j v ht)

variable {L : Layer A.next} {F : FamilyOf (n := 1) (extend h (Native.constant L (site 0)))}

def oneArrow (v : Cells.Hom L x x) (r : Cells.times L ⟨d,h⟩ rfl v v = v) :
    Step (selectObj x).next (indiscrete (vertex d width).next) L where
  val _ _ := v
  mult := by
    intro i a b c s t u
    cases s with
    | low l => exact False.elim l
    | top hi =>
      obtain rfl : i = ⟨d,h⟩ := Fin.ext hi
      exact r.symm

theorem idempotent {v : Cells.Hom L x x} (r : IsIdentity F a x v) :
    Cells.times L ⟨d,h⟩ rfl v v = v := by
  have i := r.1 x v
  rw [ground_eq] at i
  exact i

def oneMap {v : Cells.Hom L x x} (r : IsIdentity F a x v) :=
  String.extendMap (topMap (oneArrow v (idempotent r))) h

theorem one_preserves (u : UnitMarking F) {v : Cells.Hom L x x} (r : IsIdentity F a x v) :
    Labels.Preserves (n := 1) (oneMap r) (J₁ h) F :=
  lift_preserves u (fun _ j => Fin.elim0 j) (fun _ _ _ => r)

def oneSelector (u : UnitMarking F) {v : Cells.Hom L x x} (r : IsIdentity F a x v) :
    Marking.Hom (J₁ h ()) (F a) := arrowAt (one_preserves u r) ()

theorem one_selected (u : UnitMarking F) {v : Cells.Hom L x x} (r : IsIdentity F a x v) :
    ((oneSelector u r).map.val (theta 1).pt).app (m := 0)
      (String.point (Native.constant (indiscrete (vertex d width).next) (site 0)) (a := ()) ()) =
        String.point (Native.constant L (site 0)) x :=
  String.point_map (a := ()) (topMap (oneArrow v (idempotent r))) ()

end PointModel

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
