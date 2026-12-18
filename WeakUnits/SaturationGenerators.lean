module
public import WeakUnits.SplitRepresentables

@[expose] public section

/-! # Marked boundary inclusions for the union of identity components -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Saturation
variable (d : C.hom y x) (r : C.hom x y)
open Pasting (SimpIso Sub)
open Pasting.Degeneracy (project inject)

open Pasting.Skeleta (boundary attachBoundary)
abbrev domain (n : Nat) :=
  Frame.object (rep r) (Pasting.Below.embed (attachBoundary (n+1)))

def kind : Collapses C := ⟨Unit,fun _ => y,fun _ => x,fun _ => d⟩

def vertex (t : Arrow 0 (n+1)) : ((domain r n).obj y).obj 0 :=
  ((Frame.edge (rep r) (Pasting.Below.embed (attachBoundary (n+1)))).val y).app
    (C.unit y,⟨t,Frame.all_vertices n t trivial⟩)

def marks (n : Nat) : Marks (kind d) (domain r n) :=
  ⟨fun _ z => ∃ t, vertex r t = z⟩

def test (n : Nat) :=
  Frame.based (rep r) (attachBoundary (n+1)) (marks d r n).inclusion

theorem at_vertex (s : Transform (domain r n) T) (t : Arrow 0 (n+1)) :
    (evaluate y T).app ((Tensor.curry ((Frame.edge (rep r)
      (Pasting.Below.embed (attachBoundary (n+1)))).thenMap s)).val
        t (Frame.all_vertices n t trivial)) = (s.val y).app (vertex r t) := rfl

theorem accepts (s : Transform (domain r n) T) :
    (marks d r n).Accepts s ↔
      Frame.Condition (rep r) (attachBoundary (n+1)) (selected d T) s := by
  constructor
  · intro h t _
    exact h ⟨(),_,⟨t,rfl⟩⟩
  rintro h ⟨i,z,t,rfl⟩
  exact h t (Frame.all_vertices n t trivial)

variable {d r}
theorem valid (e : C.mul r d = C.unit x) (k : InjectiveFibrant T)
    (h : Vertical.Anodyne (Pasting.inside (T.act d).range (T.act d).saturation)) (n : Nat) :
    TrivialFibration ((test d r n).inc.into T) :=
  Frame.conditioned _ _ (vertices d T) (Frame.all_vertices n) (marks d r n).inclusion
    (fun s => (accepts d r _).mp ((marks d r n).restriction s))
    ((fibration_iff d r T).mpr
      ((Pasting.Degeneracy.test_iff (retract e T) (fibration d r T e k)).mp h))

def sectionMap (d : C.hom y x) (T : Pre C) :=
  ((evaluate x T).thenMap (inject (T.act d))).thenMap (compare d T).inv

theorem section_eq (e : C.mul r d = C.unit x) (T : Pre C) :
    (sectionMap d T).thenMap (proj d r T) = Pasting.identity _ := by
  apply Pasting.Map.ext
  intro n s
  apply (yoneda x T).one n
  exact (congrArg (fun f => Map.app f ((T.act d).app ((evaluate x T).app s)))
    (reduction r T)).trans (retract e T _)

theorem criterion (e : C.mul r d = C.unit x) (k : InjectiveFibrant T)
    (l : ∀ n, Extends (test d r n).inc T) :
    Vertical.Anodyne (Pasting.inside (T.act d).range (T.act d).saturation) := by
  apply Pasting.Degeneracy.test_of_trivial (retract e T)
  apply (fibration_iff d r T).mp
  apply Frame.reduce _ _ (section_eq e T)
  intro n
  exact Frame.detect _ _ (mono e) (vertices d T) (Frame.all_vertices n)
    (marks d r n).inclusion (fun s a =>
      (marks d r n).extensions (fun _ => object_kan k _) s ((accepts _ _ _).mpr a)) (l n)

end Saturation

end
end Entire
end Positive
end WeakUnits.Theta
