module
public import WeakUnits.PrismEvaluation
public import WeakUnits.TransportArrows

@[expose] public section

/-! # An interval with arbitrary vertex colours supplies inverse triangles -/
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

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

open Outer (ob arr tri one dom cod)
variable {Y Z : Pre (wreath C)}

abbrev Palette (A : Shape C) := Vtx A.len → Fin 2

structure Sweep (X Y : Pre (wreath C)) where
  run : ∀ S, Palette S → Map (X.obj S) (Y.obj S)
  natural : ∀ {A S n} (g : Hom A S) (p : Palette S) (x : (X.obj S).obj n),
    (run A (p ∘ Ordinal.atVertex g.outer)).app ((X.act g).app x) =
      (Y.act g).app ((run S p).app x)

namespace Sweep
variable (r : Sweep X Y) (x : (ob X).obj 0)

def side (i : Fin 2) : Transform X Y :=
  ⟨fun A => r.run A (fun _ => i),fun f x => r.natural f (fun _ => i) x⟩

def value (A : Shape C) (p : Palette A) : (Y.obj A).obj 0 :=
  (r.run A p).app ((X.act ((wreath C).last A)).app x)

theorem face (g : Hom A S) (p : Palette S) (q : Palette A)
    (e : p ∘ Ordinal.atVertex g.outer = q) :
    (Y.act g).app (r.value x S p) = r.value x A q := by
  subst q
  exact (r.natural _ _ _).symm.trans (congrArg (r.run _ _).app
    ((X.comp _ _ _).trans (congrArg (fun f => (X.act f).app x) ((wreath C).unique _))))

def pair (i j : Fin 2) (k : Vtx 1) := if k.val = 0 then i else j
def swap (i j : Fin 2) (k : Vtx 2) := if k.val = 1 then j else i
def step (i j) := r.value x (susp C.pt) (pair i j)
def point (i) := r.value x (pt C) (fun _ => i)

theorem start (i j) : (dom Y).app (r.step x i j) = r.point x i :=
  r.face x (Strings.source C.pt) _ _ rfl

theorem stop (i j) : (cod Y).app (r.step x i j) = r.point x j :=
  r.face x (Strings.target C.pt) _ _ rfl

theorem by_two {f g : Vtx 1 → Fin 2} (a : f 0 = g 0) (b : f 1 = g 1) : f = g := by
  funext i
  rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i with rfl|rfl
  · exact a
  exact b

variable {Z : Simp} (B : Boundary (restrict W.step Y) Z)

theorem cancels (i j) :
    Outer.Cancels B (r.step x i j) (r.step x j i) := by
  refine ⟨(one Y).app (r.point x i),⟨r.value x (rep C.pt 2) (swap i j),?_,?_,?_⟩,
    Pasting.Arc.Rel.of_eq (congrArg (one Y).app (r.start x i j).symm)⟩
  · exact r.face x (leg C.pt .fst) (swap i j) (pair i j) (by_two rfl rfl)
  · exact r.face x (leg C.pt .snd) (swap i j) (pair j i) (by_two rfl rfl)
  exact (r.face x (leg C.pt .out) (swap i j) (fun _ => i) (by_two rfl rfl)).trans
    (r.face x ((wreath C).last (susp C.pt)) (fun _ => i) (fun _ => i) rfl).symm

theorem inverse (p : Palette (susp C.pt)) :
    Outer.Invertible B (r.value x (susp C.pt) p) := by
  have v : p = pair (p 0) (p 1) := by_two rfl rfl
  rw [v]
  exact ⟨r.step x (p 1) (p 0),(r.stop x _ _).trans (r.start x _ _).symm,
    (r.stop x _ _).trans (r.start x _ _).symm,r.cancels x B _ _,r.cancels x B _ _⟩

end Sweep

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
