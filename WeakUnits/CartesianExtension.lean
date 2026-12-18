module
public import WeakUnits.CartesianBox

@[expose] public section

/-! # The injective lifting property for two varying presheaf factors -/
namespace WeakUnits.Theta
open Site
open Pasting (Simp Map KanObject KanFibration TrivialFibration Truncated SimpIso HEquiv Homotopic)
variable {C : Cat} {S : Support C} {d : Height S}
    {x y z w : C.Obj} {K L : SetPre C} {X Y : Pre C} {n : Nat}
noncomputable section

namespace Cartesian
open Positive Entire
variable {A B R : Pre C}
variable {a : Transform A B} {i : Transform X Y}
    {s : Transform (prod A Y) R} {t : Transform (prod B X) R}

theorem extend (h : SmallObject.Mono a) (k : SmallObject.Mono i) (e : Matches a i s t)
    (r : InjectiveFibrant R) (v : ∀ x, VerticalTest (i.val x)) :
    ∃ q : Transform (prod B Y) R, (left a Y).thenMap q = s ∧ (right B i).thenMap q = t := by
  have d := (domain a i).localTest (fun x => Pasting.Boxes.right _ (v x))
  obtain ⟨q,b⟩ := r (transform (domain a i).embed) (domain a i).monic d (glued h k e)
  have atEq {x n} (u : ((domain a i).diagram.obj x).obj n) :
      (q.val x).app u.val = ((glued h k e).val x).app u :=
    SmallObject.apply_eq b u
  exact ⟨q,Transform.ext fun x _ z =>
    (atEq (x := x) ⟨((a.val x).app z.1,z.2),.inl ⟨z.1,rfl⟩⟩).trans ((piece h k e x).west z.1 z.2),
    Transform.ext fun x _ z =>
    (atEq (x := x) ⟨(z.1,(i.val x).app z.2),.inr ⟨z.2,rfl⟩⟩).trans ((piece h k e x).south z.1 z.2)⟩

def empty (C : Cat) : Pre C where
  obj _ := Pasting.discrete Empty
  act _ := Pasting.identity _
  ident _ := rfl
  comp _ _ _ := rfl

def first (B : Pre C) : Transform (empty C) B where
  val _ := ⟨fun x => (nomatch x),fun _ x => nomatch x⟩
  natural _ x := nomatch x

theorem extend_one (B : Pre C) (t : Transform (prod B X) R) (k : SmallObject.Mono i)
    (r : InjectiveFibrant R) (v : ∀ x, VerticalTest (i.val x)) :
    ∃ q : Transform (prod B Y) R, (right B i).thenMap q = t := by
  let s : Transform (prod (empty C) Y) R :=
    ⟨fun _ => ⟨fun x => (nomatch x.1),fun _ x => nomatch x.1⟩,fun _ x => nomatch x.1⟩
  obtain ⟨q,_,b⟩ := extend (a := first B) (s := s) (t := t)
    (fun _ _ {x} => nomatch x) k (fun _ => fun {_} x => nomatch x) r v
  exact ⟨q,b⟩

end Cartesian

end
end WeakUnits.Theta
