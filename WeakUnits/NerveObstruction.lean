module
public import WeakUnits.ConeObstruction
public import WeakUnits.NerveContraction
public import WeakUnits.FunctionHomotopy

@[expose] public section

/-! # Restriction along a nullhomotopic map of presentation nerves -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n m : Nat}

namespace Diagram.Base
open Pasting.Fillers
variable {X Y Z : Simp} {P : Diagram J}

variable {I : Category.{0,0}}

def functionsIso (J : Category.{0,0}) (Z : Simp) :
    SimpIso (diagrams J Z) (functions (nerve J) Z) where
  to :=
    { app := fun t => ⟨fun w => t.val w.1 w.2,fun u w => (t.natural u w.1 w.2).symm⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun t => ⟨fun p u => t.app (p,u),fun v p u => (t.natural v (p,u)).symm⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

def pull (f : Map (nerve I) (nerve J)) (Z : Simp) :
    Map (diagrams J Z) (diagrams I Z) :=
  ((functionsIso J Z).to.thenMap (Functions.pre f Z)).thenMap (functionsIso I Z).inv

theorem pull_homotopy {f g : Map (nerve I) (nerve J)} (w : Homotopic f g) (Z : Simp) :
    Homotopic (pull f Z) (pull g Z) :=
  ((Functions.homotopic w Z).pre (functionsIso J Z).to).post (functionsIso I Z).inv

theorem evaluate_uniform (z : Z.obj n) (a : J.Obj) :
    ((fixedBase J Z).eval a).app ((uniform J Z).app z) = z := Z.ident z

theorem constant_pull (I : Category.{0,0}) (a : J.Obj) :
    ((fixedBase J Z).eval a).thenMap (uniform I Z) =
      pull (induced (fix I a)) Z :=
  Map.ext fun t => Cone.ext fun _ u => ((fixedBase J Z).eval a).natural u t |>.symm

theorem contractions (h : Contracts J) (Z : Simp) : HEquiv (uniform J Z) := by
  refine ⟨(fixedBase J Z).eval h.point,.of_eq (Map.ext fun t => evaluate_uniform t h.point),?_⟩
  exact (Homotopic.of_eq (constant_pull J h.point)).trans (pull_homotopy h.eq Z).symm

theorem null_pull (f : Fun I J) {b : J.Obj}
    (h : Homotopic (induced f) (induced (fix I b))) (t : (diagrams J Z).obj 0) :
    Null (((fixedBase J Z).restrict f).app t) := by
  refine ⟨((fixedBase J Z).eval b).app t,?_⟩
  have u := pull_homotopy h Z
  rw [← constant_pull] at u
  exact u.vertices t

theorem reindex_null (A : Base P Z) (f : Fun I J) {b : J.Obj}
    (h : Homotopic (induced f) (induced (fix I b))) (s : P.limit.obj 0) :
    Null ((A.reindex f).projMap.onLimit.app ((P.restrict f).app s)) :=
  null_pull f h (A.projMap.onLimit.app s)
end Diagram.Base
end WeakUnits.Bar
