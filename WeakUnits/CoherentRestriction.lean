module
public import WeakUnits.DiagramHomotopy
public import WeakUnits.RectangularUnit
public import WeakUnits.PositiveNormalForms

@[expose] public section

/-! # Restriction to a subcategory followed by the coherent comparison -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

def identical (V : Wide D) : Index V V where
  obj s := s
  map a := a
  ident _ := rfl
  comp _ _ := rfl
  keep h := h

def coherent (F : Index V W) (P Q : Space W) :
    Map (P.maps Q) (derived (P.pull F) (Q.pull F)) :=
  ((unit F Q).out P).thenMap (forward F P (Q.pull F))

def asDerived (L T : Space V) : Map (L.maps T) (derived L T) := coherent (identical V) L T

def pullMap (F : Index V W) (P Q : Space W) : Map (P.maps Q) ((P.pull F).maps (Q.pull F)) :=
  ⟨fun f => f.pull F,fun _ _ => rfl⟩

theorem eval_strict (F : Index V W) (f : (P.maps Q).obj n) (p : Strand V m) (u : Arrow m n)
    (t : (P.obj (F.obj p.last)).obj m) :
    eval ((coherent F P Q).app f) p u t =
      ((Q.pull F).act (p.hom 0 m (Nat.zero_le _) (Nat.le_refl _)).val
        (p.hom _ _ _ _).property).app ((f.val _).app (m := m) (t,u)) := by
  refine (at_principal (f.seq (unit F Q)) p u t).trans ?_
  have eq {a b} {i j : C.hom a b} (h : W.has i) (k : W.has j) (z : (Q.obj b).obj m)
      (e : i = j) : (Q.act i h).app ((Q.obj b).act (Arrow.ident m) z) = (Q.act j k).app z := by
    subst i
    rw [(Q.obj b).ident]
  exact eq _ _ _ (C.right _)

theorem by_eval {a b : (derived L T).obj n}
    (h : ∀ {m} (p : Strand V m) (u : Arrow m n) (z : (L.obj p.last).obj m),
      eval a p u z = eval b p u z) : a = b := by
  apply Bar.Bifunctor.Family.ext
  intro m p u _
  apply Pasting.Map.ext
  intro k t
  refine (eval_at a p u t.2 t.1).trans (Eq.trans ?_ (eval_at b p u t.2 t.1).symm)
  exact congrArg (T.act (p.front t.2).val (p.front t.2).property).app (h _ _ _)

theorem factors (F : Index V W) (P Q : Space W) :
    coherent F P Q = (pullMap F P Q).thenMap (asDerived _ _) := by
  apply Pasting.Map.ext
  intro n f
  exact by_eval fun p u t => (eval_strict F f p u t).trans
    (eval_strict (n := n) (P := P.pull F) (Q := Q.pull F) (identical V) (f.pull F) p u t).symm

theorem coherent_equiv (F : Index V W) (P : Space W) (h : Mor.Weak (unit F Q))
    (k : Fibrant Q) (a : ∀ s, Pasting.KanObject (Q.obj (F.obj s))) :
    Pasting.HEquiv (coherent F P Q) :=
  (Mor.out_equiv h k (fibrant F a) P).comp (.of_iso (adjunction _ _ _))

theorem rect_equiv (n) (P : Space (site n)) {T : Pre (theta n)}
    (h : SegalFibrant (Support.thetaSystem n) T) :
    Pasting.HEquiv (coherent (Rect.rho n) P (restrict (site n) T)) :=
  coherent_equiv _ _ (density n h) ((Forms.thetaForms n).restrict_fibrant h.injective)
    (fun _ => object_kan h.injective _)


end Ran
end Positive
end WeakUnits.Theta
