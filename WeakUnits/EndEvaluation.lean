module
public import WeakUnits.RestrictEnd

@[expose] public section

/-! # The restriction on derived maps is literal restriction on all strings -/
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

def parameters (F : Index V W) : Ordinary.Fun (Rect.params V) (Rect.params W) where
  obj x := F.obj x
  map f := ⟨F.map f.val,F.keep f.property⟩
  one x := Subtype.ext (F.ident x)
  mul a b := Subtype.ext (F.comp a.val b.val)

theorem eval_res (F : Index V W) (r : (derived P Q).obj n) (p : Strand V m) (u : Arrow m n)
    (v : (P.obj (F.obj p.last)).obj m) :
    eval ((res F P Q).app r) p u v = eval r (p.post (parameters F)) u v := by
  let f := (backward (identical W) P Q).app r
  refine (at_principal (f.seq (reduce F Q)) p u v).trans ?_
  exact (at_principal f (p.post (parameters F)) u v).symm.trans
    (congrArg (fun e => eval e (p.post (parameters F)) u v)
      ((adjunction (identical W) P Q).right r))

theorem res_item (F : Index V W) (r : (derived P Q).obj n) (p : Strand V m) (u : Arrow m n) :
    ((res F P Q).app r).val p u trivial = r.val (p.post (parameters F)) u trivial := by
  apply Pasting.Map.ext
  intro k t
  refine (eval_at _ p u t.2 t.1).trans (Eq.trans ?_ (eval_at r (p.post (parameters F)) u t.2 t.1).symm)
  exact congrArg ((Q.pull F).act _ (p.front t.2).property).app (eval_res F r _ _ _)

theorem evaluate_res (F : Index V W) (r : (derived P Q).obj n) (s : D.Obj)
    (v : (P.obj (F.obj s)).obj 0) :
    (evaluate _ _ s v).app ((res F P Q).app r) = (evaluate P Q _ v).app r := by
  let p : Strand V n := Bar.String.const (J := Rect.params V) s n
  refine (eval_res F r p (Arrow.ident n) ((P.obj _).constant v n)).trans ?_
  have e : p.post (parameters F) = Bar.String.const (J := Rect.params W) (F.obj s) n :=
    Bar.String.ext (fun _ _ => rfl) (fun _ _ _ _ => heq_of_eq (Subtype.ext (F.ident s)))
  have aux {a b : Strand W n} (h : a = b) {x : (P.obj a.last).obj n}
      {y : (P.obj b.last).obj n} (e : HEq x y) :
      HEq (eval r a (Arrow.ident n) x) (eval r b (Arrow.ident n) y) := by
    cases h
    cases eq_of_heq e
    rfl
  exact eq_of_heq (aux e HEq.rfl)


end Ran
end Positive
end WeakUnits.Theta
