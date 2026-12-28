module
public import WeakUnits.NativeSelectorProduct
public import WeakUnits.SelectorSections
public import WeakUnits.RecursiveFour

@[expose] public section

variable {width : Nat}

/-! # A complete set-level test for weak units -/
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
    {h : d < width} {T : Pre (theta (n+1))} {e : A.Ends}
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
namespace AtZero
open SelectorZero
variable {L : System A.next (site 0)}
  {D : FamilyOf (n := 1) (extend h L)} (w : Closed h (down D) a)
  (p : Cells.Hom (atoms L) x x)

def select (D : FamilyOf (n := 1) (extend h L)) (p : Cells.Hom (atoms L) x x) :
    Marking.Hom J (down D (bd x x)) := SelectorZero.choose (down D) (bd x x) p

theorem picks : Picks D p () (select D p) := rfl

theorem good : GoodPoint D x J := ⟨SelectorZero.point,
  fun y => pair markedOne (down D) PUnit.unit (bd x y),
  fun y => pair (down D) markedOne (bd y x) PUnit.unit⟩

def Bij {I : Type} (f : I → I) := Function.Injective f ∧ Function.Surjective f

theorem left_iff (y : A.X a) :
    Pointwise (send (leftAction (table h w) x y (select D p))) ↔
      Bij (fun v : Cells.Hom (atoms L) x y => mul h p v) := by
  let f := leftAction (table h w) x y (select D p)
  have e : (fun v : Cells.Hom (atoms L) x y =>
      (f.map.val (theta 0).pt).app (m := 0) ((),v)) =
      fun v : Cells.Hom (atoms L) x y => mul h p v :=
    funext fun v => strict_left (t := (theta 0).pt) w (select D p) () v
  exact (left_criterion (down D) (down D) (bd x y) (bd x y) f).trans (iff_of_eq (congrArg Bij e))

theorem right_iff (y : A.X a) :
    Pointwise (send (rightAction (table h w) y x (select D p))) ↔
      Bij (fun v : Cells.Hom (atoms L) y x => mul h v p) := by
  let f := rightAction (table h w) y x (select D p)
  have e : (fun v : Cells.Hom (atoms L) y x =>
      (f.map.val (theta 0).pt).app (m := 0) (v,())) =
      fun v : Cells.Hom (atoms L) y x => mul h v p :=
    funext fun v => strict_right (t := (theta 0).pt) w (select D p) () v
  exact (right_criterion (down D) (down D) (bd y x) (bd y x) f).trans (iff_of_eq (congrArg Bij e))

theorem bijections :
    WeakAt (U := D) w p ↔ mul h p p = p ∧
      (∀ y : A.X a, Bij (fun v : Cells.Hom (atoms L) x y => mul h p v)) ∧
      ∀ y : A.X a, Bij (fun v : Cells.Hom (atoms L) y x => mul h v p) := by
  refine (intrinsic w (FourNerve.basis (down D)) good (picks p)).trans ?_
  unfold StrictTest
  rw [ground_eq]
  exact and_congr Iff.rfl (and_congr (forall_congr' (left_iff w p)) (forall_congr' (right_iff w p)))

theorem acts :
    WeakAt (U := D) w p ↔ Acts (atoms L) ⟨d,h⟩ rfl (fun _ => Eq) p := by
  rw [bijections]
  constructor
  · rintro ⟨i,l,r⟩
    constructor
    · intro y v
      apply (l y).1
      exact ((atoms L).laws.1 (.top (i := ⟨d,h⟩) rfl x x x) (.top (i := ⟨d,h⟩) rfl x x y)
        (.top (i := ⟨d,h⟩) rfl x x y) (.top (i := ⟨d,h⟩) rfl x x y) p p v).symm.trans
          (congrArg (fun e => mul h (N := L) e v) i)
    · intro y v
      apply (r y).1
      exact ((atoms L).laws.1 (.top (i := ⟨d,h⟩) rfl y x x) (.top (i := ⟨d,h⟩) rfl y x x)
        (.top (i := ⟨d,h⟩) rfl x x x) (.top (i := ⟨d,h⟩) rfl y x x) v p p).trans
          (congrArg (fun e => mul h (N := L) v e) i)
  rintro ⟨l,r⟩
  exact ⟨l x p,fun y => ⟨fun v u a => (l y v).symm.trans (a.trans (l y u)),
    fun v => ⟨v,l y v⟩⟩,fun y => ⟨fun v u a => (r y v).symm.trans (a.trans (r y u)),
    fun v => ⟨v,r y v⟩⟩⟩

end AtZero

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
