module
public import WeakUnits.DiagramSubobjects

@[expose] public section

/-! # Gluing on the pushout product of a diagram inclusion and a parameter inclusion -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Box
variable {a : Mor P Q} {i : Map K L}
    {s : Mor (P.tensor L) R} {t : Mor (Q.tensor K) R}

def Matches (a : Mor P Q) (i : Map K L) (s : Mor (P.tensor L) R) (t : Mor (Q.tensor K) R) :=
  ∀ x, Pasting.Boxes.Pair (a.val x) i (s.val x) (t.val x)


noncomputable def piece (h : a.Monic) (k : ∀ n, Function.Injective (@i.app n))
    (e : Matches a i s t) (x) := Pasting.Boxes.glue (h x) k (e x)

noncomputable def glued (h : a.Monic) (k : ∀ n, Function.Injective (@i.app n))
    (e : Matches a i s t) : Mor (domain a i).diagram R where
  val x := (piece h k e x).map.asMap
  natural := by
    rintro x y n f w ⟨⟨u,v⟩,⟨z,g⟩|⟨z,g⟩⟩
    · change (a.val y).app z = u at g
      subst u
      let c := piece h k e
      let left : ((domain a i).diagram.obj x).obj n :=
        ((domain a i).diagram.act f w).app (m := n) ⟨((a.val y).app z,v),.inl ⟨z,rfl⟩⟩
      let right : ((domain a i).diagram.obj x).obj n :=
        ⟨((a.val x).app ((P.act f w).app z),v),.inl ⟨(P.act f w).app z,rfl⟩⟩
      have eq : left = right := Subtype.ext (congrArg (fun l => (l,v)) (a.natural f w z).symm)
      exact (congrArg (c x).map.asMap.app eq).trans
        (((c x).west ((P.act f w).app z) v).trans
          ((s.natural f w (z,v)).trans (congrArg (R.act f w).app ((c y).west z v).symm)))
    change i.app z = v at g
    subst v
    exact ((piece h k e x).south ((Q.act f w).app u) z).trans ((t.natural f w (u,z)).trans
      (congrArg (R.act f w).app ((piece h k e y).south u z).symm))

theorem extend (h : a.Monic) (k : ∀ n, Function.Injective (@i.app n)) (e : Matches a i s t)
    (r : Fibrant R) (d : (domain a i).embed.Local) :
    ∃ q : Mor (Q.tensor L) R, (a.tensor L).seq q = s ∧ (Q.vary i).seq q = t := by
  obtain ⟨q,b⟩ := r _ (domain a i).monic d (glued h k e)
  have atEq {x n} (v : ((domain a i).diagram.obj x).obj n) :
      (q.val x).app v.val = ((glued h k e).val x).app v :=
    congrArg (fun p : Mor (domain a i).diagram R => (p.val x).app v) b
  exact ⟨q,Mor.ext fun x _ z =>
    (atEq (x := x) ⟨((a.val x).app z.1,z.2),.inl ⟨z.1,rfl⟩⟩).trans ((piece h k e x).west z.1 z.2),
    Mor.ext fun x _ z =>
    (atEq (x := x) ⟨(z.1,i.app z.2),.inr ⟨z.2,rfl⟩⟩).trans ((piece h k e x).south z.1 z.2)⟩

end Box

end Positive
end WeakUnits.Theta
