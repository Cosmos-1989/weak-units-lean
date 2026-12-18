module
public import WeakUnits.OuterCongruence
public import WeakUnits.EdgeCompression

@[expose] public section

/-! # Invertible arrows in the relative Segal diagram and transport of inverse data -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

variable {f g h j r s : (arr X).obj 0} {a b c : (ob X).obj 0}

def Cancels (A : Boundary (restrict W.step X) Z) (f g : (arr X).obj 0) :=
  ∃ u, Tri X f g u ∧ Same A u ((one X).app ((dom X).app f))

structure Inverse (A : Boundary (restrict W.step X) Z) (f g : (arr X).obj 0) : Prop where
  forward : (cod X).app f = (dom X).app g
  backward : (cod X).app g = (dom X).app f
  left : Cancels A f g
  right : Cancels A g f

def Invertible (A : Boundary (restrict W.step X) Z) (f : (arr X).obj 0) :=
  ∃ g, Inverse A f g

theorem invertible_one (A : Boundary (restrict W.step X) Z) (a : (ob X).obj 0) :
    Invertible A ((one X).app a) := by
  have e := tri_left ((one X).app a)
  erw [dom_one] at e
  have h : Cancels A ((one X).app a) ((one X).app a) :=
    ⟨_,e,Rel.of_eq (congrArg (one X).app (dom_one a)).symm⟩
  exact ⟨_,(cod_one _).trans (dom_one _).symm,(cod_one _).trans (dom_one _).symm,h,h⟩

variable {u v : (arr X).obj 1} {i j : Fin 2}

theorem together (e : (cod X).app u = (dom X).app v) (i : Fin 2) :
    (cod X).app (atEnd u i) = (dom X).app (atEnd v i) :=
  (Pasting.Arc.natural (cod X) u i).trans
    ((congrArg (fun w => atEnd w i) e).trans (Pasting.Arc.natural (dom X) v i).symm)

theorem lift_triangle (k : Binary A) (e : (cod X).app u = (dom X).app v)
    (m : Tri X (atEnd u i) (atEnd v i) f) :
    ∃ z : (tri X).obj 1, (legMap X .fst).app z = u ∧ (legMap X .snd).app z = v ∧
      (legMap X .out).app (atEnd z i) = f := by
  obtain ⟨t,l,r,w⟩ := m
  have b : (strip A).app t = atEnd (join A e) i := chain_ext A l r
  obtain ⟨z,j,g⟩ := Pasting.Arc.lift (Pasting.TrivialFibration.kan k) (join A e) i t b
  exact ⟨z,congrArg (fun a : (chains A).obj 1 => a.item (0 : Fin 2)) g,
    congrArg (fun a : (chains A).obj 1 => a.item (1 : Fin 2)) g,
    (congrArg (legMap X .out).app j).trans w⟩

theorem transport_cancel (k : Binary A) (l : KanFibration (edgeBase A))
    (e : (cod X).app u = (dom X).app v) (b : (cod X).app v = (dom X).app u)
    (h : Cancels A (atEnd u i) (atEnd v i)) (j : Fin 2) :
    Cancels A (atEnd u j) (atEnd v j) := by
  obtain ⟨t,m,d⟩ := h
  obtain ⟨z,rfl,rfl,rfl⟩ := lift_triangle k e m
  have g : (edgeBase A).app ((legMap X .out).app z) =
      (edgeBase A).app ((one X).app ((dom X).app ((legMap X .fst).app z))) :=
    Boundary.Pair.ext ((dom_out z).trans (dom_one _).symm)
      ((cod_out z).trans (b.trans (cod_one _).symm))
  have eq (a) : atEnd ((one X).app ((dom X).app ((legMap X .fst).app z))) a =
      (one X).app ((dom X).app (atEnd ((legMap X .fst).app z) a)) :=
    (Pasting.Arc.natural ((dom X).thenMap (one X)) _ a).symm
  refine ⟨_,⟨atEnd z j,Pasting.Arc.natural _ _ _,Pasting.Arc.natural _ _ _,Pasting.Arc.natural _ _ _⟩,?_⟩
  exact (Pasting.Arc.carry l g i j ((Rel.of_eq (Pasting.Arc.natural _ z i).symm).trans
    (d.trans (Rel.of_eq (eq i).symm)))).trans (Rel.of_eq (eq j))

end
end Outer

end Positive
end WeakUnits.Theta
