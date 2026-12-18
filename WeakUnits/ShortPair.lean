module
public import WeakUnits.ShortDiagram

@[expose] public section

/-! # Exact restriction of an object map and a natural family of arrow maps -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

noncomputable section
namespace Short
variable {P Q R G : Space W.step} {S A B : Shape C}

variable (p : Pair P Q)

theorem compatible (S : Shape C) (l : S.len ≤ 1) :
    ∃ f : Map (P.obj S) (Q.obj S), (S = pt C → HEq f p.v) ∧
      (∀ t, S = susp t → HEq f (p.e t)) := by
  rcases cases_short l with rfl|⟨t,rfl⟩
  · refine ⟨p.v,fun _ => HEq.rfl,fun t h => ?_⟩
    exact absurd (congrArg Shape.len h) (Nat.zero_ne_one)
  · refine ⟨p.e t,fun h => ?_,fun u h => ?_⟩
    · exact absurd (congrArg Shape.len h.symm) Nat.zero_ne_one
    · rw [susp_inj h]

def send (S : Shape C) (l : S.len ≤ 1) := (compatible p S l).choose

theorem zero (l : (pt C).len ≤ 1) : send p (pt C) l = p.v :=
  eq_of_heq ((compatible p _ l).choose_spec.1 rfl)

theorem one (x : C.Obj) (l : (susp x).len ≤ 1) : send p (susp x) l = p.e x :=
  eq_of_heq ((compatible p _ l).choose_spec.2 x rfl)

theorem natural (f : Hom A B) (h : W.step.has f) (l : B.len ≤ 1)
    (t : (P.obj B).obj n) :
    (send p A (Nat.le_trans (Runs.size h.1) l)).app ((P.act f h).app t) =
    (Q.act f h).app ((send p B l).app t) := by
  rcases cases_short l with rfl|⟨y,rfl⟩
  · have u : A.len ≤ 0 := Runs.size h.1
    obtain rfl := Probes.Spine.empty (Nat.eq_zero_of_le_zero u)
    obtain rfl : f = unit (pt C) := point_one (Nat.eq_zero_of_le_zero (f.outer.bound 0 _))
    exact (congrArg (send p (pt C) l).app (P.ident t)).trans (Q.ident _).symm
  rcases cases_short (S := A) (Nat.le_trans (Runs.size h.1) l) with rfl|⟨x,rfl⟩
  · rw [zero,one]
    obtain ⟨i,hi,rfl⟩ : ∃ i hi, f = vertex (susp y) i hi := ⟨_,_,point_repr f⟩
    exact p.endpt _ _ _
  · rw [one,one]
    obtain ⟨g,rfl⟩ : ∃ g : C.hom x y, f = up g :=
      ⟨_,Rect.Prolong.determined f h.1⟩
    exact p.nat g (h.2 (0 : Fin 1) (0 : Fin 1) (self (0 : Fin 1))) t

def restrictPair : Mor (obj P) Q where
  val S := ⟨fun t => (send p S t.property).app t.val,
    fun f t => (send p S t.property).natural f t.val⟩
  natural f h t := natural p f h t.property t.val

end Short
end

end Positive
end WeakUnits.Theta
