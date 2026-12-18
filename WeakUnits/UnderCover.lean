module
public import WeakUnits.CartesianVertices
public import WeakUnits.CompletenessDescent

@[expose] public section

/-! # After suspension a change of objects is cartesian in every diagram direction -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

open Pasting (PartialMap SimpIso)
open Pasting.Arc (fibre)
open Pasting.Families (pi)
open Repetition (ground)
open Bar.Diagram.NatMap (kan_seq)
variable {f : Transform X Y} {B₀ : Support C}

open Pasting.BaseChange (Covers Pull)
open Outer.Transport (underMap)

theorem each_kan (d : KanFibration q) (S : Shape C) : KanFibration (applyEach q S) := by
  intro K U L i w a b e
  have r (j : Vtx S.len) := d i w
    (a.post (Pasting.Families.atCoord _ j)) (b.post (Pasting.Families.atCoord _ j))
    (PartialMap.ext fun t h => congrFun (Pasting.val_eq e t h) j)
  exact ⟨⟨fun t h j => (r j).choose.val t h,fun u t h => funext fun j =>
    (r j).choose.natural u t h⟩,PartialMap.ext fun t h => funext fun j =>
      Pasting.val_eq (r j).choose_spec.1 t h,PartialMap.ext fun t h => funext fun j =>
        Pasting.val_eq (r j).choose_spec.2 t h⟩

theorem forget_covers (d : Covers q) (S : Shape C) : Covers ((forget q).val S) := by
  constructor
  · intro K U L i
    exact kan_seq (TrivialFibration.kan (paired q S).trivial)
      (Pasting.Fork.first_kan (f := tips X S) (each_kan q d.1 S)) i
  intro y
  exact ⟨⟨y,fun _ j => (d.2 ((atV X S j).app y)).choose,
    fun _ j => (d.2 _).choose_spec⟩,rfl⟩

theorem pull_up (u : C.hom x y) :
    Pull ((obj q).act (up u)) (X.act (up u))
      ((forget q).val (susp y)) ((forget q).val (susp x)) := by
  refine ⟨fun _ => rfl,?_,fun a b => Labels.ext a
    (fun i j => congrArg (fun z : Labels q (susp x) _ 0 => z.tag i j) b)⟩
  intro n t z e
  have p (i : Vtx 0) (j : Vtx 1) : q.app (z.tag i j) = (atV X (susp y) j).app t :=
    (z.atTag i j).trans ((congrArg (atV X (susp x) j).app e.symm).trans (atV_act (up u) j t))
  exact ⟨⟨t,z.tag,p⟩,rfl,Labels.ext e (fun _ _ => rfl)⟩

theorem cover (d : Covers q) : Outer.CartesianCover (underMap (forget q)) :=
  ⟨fun x => forget_covers q d (susp x),fun u => pull_up q u⟩

end Change

end
end Unital

end Positive
end WeakUnits.Theta
