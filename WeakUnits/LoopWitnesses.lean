module
public import WeakUnits.PinnedWitness

@[expose] public section

/-! # Testing a proposed unit on families of triangles up to homotopy -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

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

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Pasting.Translation (Test hold)
variable {r : C.Obj}

namespace Units
variable (U : ∀ a : Obj P, (Room P C.pt a a).obj 0) (δ : Separated P)

open Pasting (discrete)

def Left (a : Obj P) (r : C.Obj) (b : Obj P) :=
  ∃ (K : Simp) (g w : Map K (Room P r a b)), HEquiv g ∧ HEquiv w ∧
    Form (hold K ((move r a).app (U a))) g w

def Right (a : Obj P) (r : C.Obj) (b : Obj P) :=
  ∃ (K : Simp) (g w : Map K (Room P r b a)), HEquiv g ∧ HEquiv w ∧
    Form g (hold K ((move r a).app (U a))) w

def Self (a : Obj P) :=
  let t := hold (discrete Unit) (U a)
  Form t t t

include δ

theorem acts (g : ∀ a r b, Left U a r b ∧ Right U a r b) : Acts U := by
  intro a r b
  obtain ⟨⟨K,j,l,p,q,h⟩,⟨M,v,w,s,t,d⟩⟩ := g a r b
  obtain ⟨x,x₁,x₂,x₃⟩ := witness δ h
  obtain ⟨y,y₁,y₂,y₃⟩ := witness δ d
  exact ⟨⟨K,x,x₁,HEquiv.transport x₂.symm p,HEquiv.transport x₃.symm q⟩,
    ⟨M,y,y₂,HEquiv.transport y₁.symm s,HEquiv.transport y₃.symm t⟩⟩

theorem idem (u : ∀ a, Self U a) : Idempotent U := by
  intro a
  obtain ⟨s,l,q,r⟩ := witness δ (u a)
  have d {f : Map (discrete Unit) (Room P C.pt a a)}
      (h : Homotopic f (hold _ (U a))) : On (marks U) (f.app (m := 0) ()) :=
    (on_iff U δ _).mpr ((h.vertices ()).trans
      (congrArg (Room P C.pt a a).cls ((Room P C.pt a a).constant_zero _)))
  exact ⟨s.app (),d l,d q,d r⟩

theorem of_witnesses (s : ∀ S, (Ran.ground P).Spinal S) (u : ∀ a, Self U a)
    (g : ∀ a r b, Left U a r b ∧ Right U a r b) : Quasi (marks U) :=
  quasi U δ s (acts U δ g) (idem U δ u)

end Units

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
