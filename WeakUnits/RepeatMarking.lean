module
public import WeakUnits.MarkedRightExtension

@[expose] public section

/-! # Component markings on a diagram without specified degeneracies -/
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

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

structure Marks (B : Collapses C) (P : Space W) where
  sub : ∀ i, Sub (P.obj (B.upper i))
  closed : ∀ i, Closed (sub i)

variable (A : Marks B P)

def part (a : Entry W x) : Sub (P.obj a.src) where
  has v := ∀ i (t : C.hom (B.lower i) x) (f : (cell W B i t).To a),
    (A.sub i).has ((P.act f.leg f.mem).app v)
  stable := by
    intro m n u v h i t f
    rw [(P.act f.leg f.mem).natural]
    exact (A.sub i).stable u (h i t f)

theorem closed (a : Entry W x) : Closed (part A a) := by
  intro n m u v e h i t f
  let g := P.act f.leg f.mem
  exact A.closed i ((g.quotient_natural u).trans
    ((congrArg g.components e).trans (g.quotient_natural v).symm)) (h i t f)

theorem along (f : a.To b) : Pasting.ComponentsOf.Preserves (P.act f.leg f.mem) (part A b) (part A a) := by
  intro n v h i t g
  rw [P.comp]
  exact h i t (g.mul f)

def diagram (x : C.Obj) : Bar.Diagram (over W x) where
  obj a := (part A a).toSimp
  res f := Pasting.ComponentsOf.cut _ (Extension.along A f)
  unit v := Subtype.ext (P.ident v.val)
  comp f g v := Subtype.ext (P.comp f.leg g.leg f.mem g.mem v.val)

abbrev full (P : Space W) (x : C.Obj) := Ran.value (embed W) P x

def forget (x : C.Obj) : Bar.Diagram.NatMap (diagram A x) (full P x) :=
  ⟨fun a => (part A a).incl,fun _ _ => rfl⟩

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
