module
public import WeakUnits.EndAdjunction

@[expose] public section

/-! # Homotopy right extension represents the homotopy end of mapping spaces -/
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

variable (f : Mor (P.tensor (simplex n)) (extend F T))

theorem at_principal (p : Strand V m) (u : Arrow m n) (t : (P.obj (F.obj p.last)).obj m) :
    eval (family f) p u t =
      ((f.val (F.obj p.last)).app (m := m) (t,u)).val (principal p F) (Arrow.ident m) := by
  let b := ((f.val (F.obj p.last)).app (m := m) (t,u)).val (principal p F) (Arrow.ident m)
  have e : (p.front (Arrow.ident m)).val = D.unit p.first := congrArg Subtype.val p.front_id
  have eq {a} {g : D.hom a a} (k : V.has g) (z : (T.obj a).obj m)
      (h : g = D.unit a) : (T.act g k).app z = z := by subst g; exact T.ident _
  exact eq (p.front (Arrow.ident m)).property b e

theorem write_read : writeMap (family f) = f := by
  apply Mor.ext
  intro x k t
  apply Bar.Cone.ext
  intro m p v
  refine (at_principal f (baseString p) (v.comp t.2) (feed P p t.1 v)).trans ?_
  let y := (P.obj x).act v t.1
  let q := principal (baseString p) F
  have h := f.natural p.last.arrow p.last.pos (n := m) (y,v.comp t.2)
  have z := congrArg (fun w : ((extend F T).obj (F.obj p.last.src)).obj m =>
    w.val q (Arrow.ident m)) h
  have u := congr ((f.val x).app (m := m) (y,v.comp t.2)) (Arrow.ident m) (recover p)
  have e := eq_of_heq u
  exact z.trans (e.trans (congrArg (fun w : ((extend F T).obj x).obj m =>
    w.val p (Arrow.ident m)) ((f.val x).natural v t)))

def adjunction (F : Index V W) (P : Space W) (T : Space V) :
    Pasting.SimpIso (P.maps (extend F T)) (derived (P.pull F) T) :=
  ⟨forward F P T,backward F P T,write_read,read_write⟩

theorem natural_input (F : Index V W) (a : Mor P Q) (T : Space V) :
    (a.into (extend F T)).thenMap (forward F P T) =
      (forward F Q T).thenMap (contramap (a.pull F) T).induce := rfl

theorem natural_target (F : Index V W) (P : Space W) (b : Mor Y T) (f : Mor (P.tensor (simplex n)) (extend F Y)) :
    family (f.seq (map F b)) = (into (P.pull F) b).induce.app (family f) :=
  Bar.Bifunctor.Family.ext fun p _ _ => Pasting.Map.ext fun t =>
    (b.natural (p.front t.2).val (p.front t.2).property _).symm

end Ran
end Positive
end WeakUnits.Theta
