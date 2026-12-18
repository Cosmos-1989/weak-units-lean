module
public import WeakUnits.NativeDiskMaps
public import WeakUnits.IdentityMark
public import WeakUnits.CompletedRealization
public import WeakUnits.CoherentMaps

@[expose] public section

/-! # Functorial marked realization on all strict sources with weak-unit-preserving maps -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Native.String (bead point)
open Disks (globes)

open Outer.Comparison (unitImage)
open Realization

def marks (U : Four.{0}) : Marking (globes 4) (nerve U) where
  has := Fin.cases (unitImage U.one 0 rfl U.rel1 (j₁ U))
    (Fin.cases (unitImage U.two 1 rfl U.rel2 (j₂ U))
      (Fin.cases (unitImage U.three 2 rfl U.rel3 (j₃ U))
        (Fin.cases (unitImage U.four 3 rfl U.equal4 (j₄ U)) (fun i => Fin.elim0 i))))

variable {u v} (e : StrictMap.Unital u) (f' : StrictMap.Unital v)

def marked (e : StrictMap.Unital u) : Marking.Hom (marks U) (marks V) where
  map := onNerve u
  keep := by
    intro i
    change Fin 4 at i
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases choices with rfl|rfl|rfl|rfl
    · rintro _ ⟨a,x,t,r,rfl⟩
      exact ⟨a,u.obj x,u.one.val _ t,e.one a x t r,(disk₁ u t).symm⟩
    · rintro _ ⟨a,x,t,r,rfl⟩
      exact ⟨_,u.one.val a x,u.two.val _ t,e.two a x t r,(disk₂ u t).symm⟩
    · rintro _ ⟨a,x,t,r,rfl⟩
      exact ⟨_,u.two.val a x,u.three.val _ t,e.three a x t r,(disk₃ u t).symm⟩
    · rintro _ ⟨a,x,t,r,rfl⟩
      exact ⟨_,u.three.val a x,u.four.val _ t,e.four a x t r,(disk₄ u t).symm⟩

def real (U : Four.{0}) : Pre (theta 4) := realize (marks U)
def action (e : StrictMap.Unital u) : Transform (real U) (real V) := send (marked e)

theorem is_complete (U : Four.{0}) : Outer.CompleteSegal (real U) := complete _

theorem action_id (U : Four.{0}) :
    action (StrictMap.unital_id U) = Transform.id (real U) :=
  (congrArg send (show marked (StrictMap.unital_id U) = Marking.Hom.unit (marks U) from
    Marking.Hom.ext (onNerve_id U))).trans (send_unit _)

theorem action_seq :
    action (StrictMap.unital_seq e f') = (action e).thenMap (action f') :=
  (congrArg send (show marked (StrictMap.unital_seq e f') = (marked e).seq (marked f') from
    Marking.Hom.ext (onNerve_seq u v))).trans (send_comp _ _)

end FourNerve
end Native
end
end WeakUnits.Cells
