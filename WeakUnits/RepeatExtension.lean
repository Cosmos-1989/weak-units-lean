module
public import WeakUnits.RepeatMarking

@[expose] public section

/-! # The marked right extension of a semi-simplicial diagram -/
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

variable (A : Marks B P)

abbrev ran (P : Space W) := Ran.extend (embed W) P

def allowed (x : C.Obj) : Sub ((ran P).obj x) where
  has b := ∀ a : Entry W x, (part A a).has (((full P x).eval a).app b)
  stable := by
    intro m n u b h a
    exact (congrArg (part A a).has (((full P x).eval a).natural u b)).mpr
      ((part A a).stable u (h a))

theorem eval_res (a : Entry W x) (f : C.hom x y) (v : ((ran P).obj y).obj n) :
    ((full P x).eval a).app (((ran P).act f trivial).app v) =
      ((full P y).eval (a.push f trivial)).app v :=
  eq_of_heq (Ran.congr v (Arrow.ident n) (Bar.String.post_const _ _ _))

def post (f : C.hom x y) {i : B.kind} {t : C.hom (B.lower i) x}
    (g : (cell W B i t).To a) : (cell W B i (C.mul t f)).To (a.push f trivial) where
  leg := g.leg
  mem := g.mem
  comm := (C.assoc _ _ _).symm.trans
    ((congrArg (fun u => C.mul u f) g.comm).trans (C.assoc _ _ _))

def system : ComponentSystem (ran P) where
  part := allowed A
  closed := by
    intro x m n b c e h a
    let p := (full P x).eval a
    exact closed A a ((p.quotient_natural b).trans ((congrArg p.components e).trans
      (p.quotient_natural _).symm)) (h a)
  act := by
    intro x y f _ n b h a
    rw [eval_res]
    exact fun i t g => h _ i _ (post f g)

abbrev right := (system A).space
abbrev model := Entire.diagram (right A)

theorem fibrant (k : ∀ x, KanObject (P.obj x)) : Fibrant (right A) :=
  (system A).fibrant (Ran.fibrant _ k)

theorem entries {b : ((ran P).obj x).obj n} (h : (allowed A x).has b)
    (p : Bar.String (over W x) m) (u : Arrow m n) : (part A p.first).has (b.val p u) :=
  closed A _ (Bar.Diagram.entry_component (P := full P x) b p u).symm (h p.first)

def cones (x : C.Obj) : Pasting.SimpIso ((right A).obj x) (diagram A x).limit where
  to :=
    { app := fun s => ⟨fun p u => ⟨_,entries A s.property p u⟩,
        fun v p u => Subtype.ext (s.val.natural v p u)⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun b => ⟨(forget A x).onLimit.app b,fun a =>
        (b.val (Bar.String.const (J := over W x) a _) (Arrow.ident _)).property⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
