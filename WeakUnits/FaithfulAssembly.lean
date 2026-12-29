module
public import WeakUnits.FaithfulLabelledTotal
public import WeakUnits.AlgebraDKLocalization

@[expose] public section

/-! # Recovering a map of labelled algebras from its resolved total presheaf -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

namespace DwyerKan
open Prolong.Full (axis AxisComplete axis_transport)
open CategoryObject (values values_good morphism)
variable {P : Inner C}

open Multi (Fold Onto OnHoms)
open Multi.OuterStep (obj map η fold unit_homs unit_onto)
open OverConstant (hom_objects rows_of_homs)
variable {U V W : Pre (product (n+1))}


namespace DiagonalModel

theorem base_determined (s : Based M) {f g : M.Hom N} (h : f.val = g.val) : f = g := by
  apply Family.Hom.ext _ h
  have p := f.over.symm.trans ((congrArg (fun a => Transform.thenMap a N.proj) h).trans g.over)
  let u := M.proj.val (0,C.pt)
  obtain ⟨v,r⟩ := TrivialFibration.lift_map (based_trivial s C.pt) (Pasting.identity _)
  have q : ((tuples C).map f.base).val (0,C.pt) = ((tuples C).map g.base).val (0,C.pt) := by
    let a := ((tuples C).map f.base).val (0,C.pt)
    let b := ((tuples C).map g.base).val (0,C.pt)
    have eq : u.thenMap a = u.thenMap b := congrArg (fun e => e.val (0,C.pt)) p
    calc a = (v.thenMap u).thenMap a := congrArg (fun d => Map.thenMap d a) r.symm
         _ = (v.thenMap u).thenMap b := congrArg v.thenMap eq
         _ = b := congrArg (fun d => Map.thenMap d b) r
  exact Map.ext fun t => congrArg (fun d => (d.app (fun _ => t)) 0) q

theorem resolved {X Y : Pre (delta C)} {f g : Transform X Y}
    (h : Resolve.map f = Resolve.map g) : f = g := by
  have e := ((Resolve.Q C).natural f).symm.trans
    ((congrArg (Resolve.unit X).thenMap h).trans ((Resolve.Q C).natural g))
  exact Transform.ext fun x k t => (Resolve.Q C).mono Y x k (SmallObject.apply_eq e t)

theorem category {P : Inner C} {X Y : (algebras P).Obj} :
    Function.Injective ((categoryOf P).map (a := X) (b := Y)) := by
  intro f g e
  have s := SegalPart.underlying P _ ((toBundle P).obj X).property
  apply total_injective (M := X.val) (N := Y.val)
  exact base_determined s (resolved e)

theorem assemble_faithful (n : Nat) {X Y : (algebraic n).Obj} :
    Function.Injective ((assemble n).map (a := X) (b := Y)) :=
  category (P := Inner.complete 0 n) (X := X) (Y := Y)

end DiagonalModel
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
