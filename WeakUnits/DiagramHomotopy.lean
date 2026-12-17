module
public import WeakUnits.WideParameters
public import WeakUnits.DiagramCylinder
public import WeakUnits.HomotopyClasses

@[expose] public section

/-! # Objectwise homotopy equivalences between injective targets induce equivalences on maps -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Mor
open Pasting.Cylinder (const)

theorem plain_forget (s : (P.maps Q).obj 0) : (forget s).plain = s :=
  Mor.ext fun x n t => congrArg (fun z => (s.val x).app (m := n) (t.1,z))
    (Arrow.ext fun i hi => (Nat.eq_zero_of_le_zero (t.2.bound i hi)).symm)

def slide (s : (G.maps P).obj n) (u : (P.maps Q).obj 1) (t : Arrow n 1) :
    (G.maps Q).obj n where
  val x := ⟨fun w => (u.val x).app ((s.val x).app w,w.2.comp t),by
    intro k m v w
    exact (congrArg (fun z => (u.val x).app (m := k) (z,(v.comp w.2).comp t))
      ((s.val x).natural v w)).trans ((u.val x).natural v ((s.val x).app w,w.2.comp t))⟩
  natural a h w :=
    (congrArg (fun z => (u.val _).app (z,w.2.comp t)) (s.natural a h w)).trans
      (u.natural a h ((s.val _).app w,w.2.comp t))

def slideHom (u : (P.maps Q).obj 1) (G : Space W) :
    Homotopy ((forget ((P.maps Q).act (const 0 0) u)).out G)
      ((forget ((P.maps Q).act (const 1 0) u)).out G) :=
  ⟨fun s t => slide s u t,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem out_path {a b : Mor P Q} (h : (P.maps Q).cls a.plain = (P.maps Q).cls b.plain)
    (G : Space W) : Homotopic (a.out G) (b.out G) := by
  have aux {s t : (P.maps Q).obj 0} (d : Components.Path (P.maps Q).edges s t) :
      Homotopic ((forget s).out G) ((forget t).out G) := by
    induction d with
    | step e =>
      obtain ⟨u,rfl,rfl⟩ := e
      exact .step (slideHom u G)
    | rev _ ih => exact .symm ih
    | concat _ _ h k => exact .trans h k
  exact aux (Quotient.exact h)

theorem inverse {a : Mor P Q} (h : a.Weak) (k : Fibrant P) (l : Fibrant Q) :
    ∃ b : Mor Q P, (P.maps P).cls (a.seq b).plain = (P.maps P).cls P.id.plain ∧
      (Q.maps Q).cls (b.seq a).plain = (Q.maps Q).cls Q.id.plain := by
  obtain ⟨u,e⟩ := (into_equiv h (Fibrant.strong k)).onto P.id.plain
  rw [← plain_forget u] at e
  exact ⟨forget u,e,(into_equiv h (Fibrant.strong l)).one (congrArg (a.out P).components e)⟩

theorem out_equiv {a : Mor P Q} (h : a.Weak) (k : Fibrant P) (l : Fibrant Q)
    (G : Space W) : HEquiv (a.out G) := by
  obtain ⟨b,u,v⟩ := inverse h k l
  exact ⟨b.out G,out_path u G,out_path v G⟩

end Mor

end Positive
end WeakUnits.Theta
