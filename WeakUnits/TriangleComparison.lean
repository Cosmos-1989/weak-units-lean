module
public import WeakUnits.NamedHoms

@[expose] public section

/-! # Comparing all three sides of a triangle through the rectangular counit -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

open Pasting.Translation (hold Faces hold_apply)
variable (k : KanRows R) (g : Segal R)

def triangle (R : Space (lattice C)) (r : C.Obj) :
    Faces (R.obj (2,r)) (R.obj (1,r)) where
  fst := eread R r (0 : Fin 2)
  snd := eread R r (1 : Fin 2)
  out := act R (Strings.leg r .out).outer (out_inc r) (C.unit r)

theorem out_square {Z : Simp} (O : Objects R Z) (r : C.Obj)
    (x : ((extended R).obj (rep r 2)).obj n) :
    (overArrow O r).to.app ((faces (extended R) r).out.app x) =
      (triangle R r).out.app (((ε R).val (2,r)).app x) :=
  (ε R).natural (x := (1,r)) (y := (2,r)) ((Strings.leg r .out).outer,C.unit r)
    ⟨out_inc r,trivial⟩ x

def liftTwo (r : C.Obj) : Map (R.obj (2,r)) ((rectified R).obj (rep r 2)) :=
  ((Ran.eta R).val (2,r)).thenMap
    (recovered (replacedObjects B) (Ran.replaced k) (replace_segal B k g) (2,r)).choose

theorem returns (r : C.Obj) :
    Homotopic ((liftTwo B k g r).thenMap ((ε (Ran.replace R)).val (2,r)))
      ((Ran.eta R).val (2,r)) :=
  (recovered (replacedObjects B) (Ran.replaced k) (replace_segal B k g)
    (2,r)).choose_spec.2.pre _

theorem face_commutes (r : C.Obj) (f : Map ((rectified R).obj (rep r 2))
    ((rectified R).obj (susp r))) (u : Arrow 1 2) (l : Increasing u)
    (e : ∀ {n} (t : ((rectified R).obj (rep r 2)).obj n),
      (overArrow (replacedObjects B) r).to.app (f.app t) =
        (act (Ran.replace R) u l (C.unit r)).app (((ε (Ran.replace R)).val (2,r)).app t)) :
    Homotopic ((liftTwo B k g r).thenMap f)
      ((act R u l (C.unit r)).thenMap ((arrowMap B).val r)) := by
  let i := overArrow (replacedObjects B) r
  apply Pasting.Translation.cancel (.of_iso i)
  refine .trans ?_ (((returns B k g r).post (act (Ran.replace R) u l (C.unit r))).trans ?_)
  · exact .of_eq (Map.ext fun t => e ((liftTwo B k g r).app t))
  exact .of_eq (Map.ext fun t =>
    ((Ran.eta R).natural (x := (1,r)) (y := (2,r)) (u,C.unit r) ⟨l,trivial⟩ t).symm.trans
      (i.right _).symm)

theorem square (r : C.Obj) :
    Faces.Square (triangle R r) (faces (rectified R) r) (liftTwo B k g r) ((arrowMap B).val r) :=
  ⟨face_commutes B k g r _ (unitStep (0 : Fin 2)).val (unitStep (0 : Fin 2)).property
      (evaluate_column (replacedObjects B) (0 : Fin 2)),
    face_commutes B k g r _ (unitStep (1 : Fin 2)).val (unitStep (1 : Fin 2)).property
      (evaluate_column (replacedObjects B) (1 : Fin 2)),
    face_commutes B k g r _ (Strings.leg r .out).outer (out_inc r)
      (out_square (replacedObjects B) r)⟩

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
