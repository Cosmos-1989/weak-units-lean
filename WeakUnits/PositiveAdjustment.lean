module
public import WeakUnits.DiagramHomotopy
public import WeakUnits.LiftEdge
public import WeakUnits.WideParameters

@[expose] public section

/-! # Exact extension over a subdiagram with a comparison through a weak span -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Adjustment

theorem move {p : Map K L} (k : KanFibration p) {x : K.obj 0} {y : L.obj 0}
    (e : L.cls (p.app x) = L.cls y) : ∃ v, p.app v = y := by
  let z : Map L (Pasting.discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
  have a : ∀ {u v}, Components.Path L.edges u v → Pasting.Arc.Rel z u v := by
    intro u v h
    induction h with
    | step t =>
      obtain ⟨t,rfl,rfl⟩ := t
      exact .step (u := t) (p := z) ⟨(),rfl⟩ rfl rfl
    | rev _ h => exact .symm h
    | concat _ _ h k => exact h.trans k
  obtain ⟨v,_,w⟩ := Pasting.Arc.lift_rel k (a (Quotient.exact e)) x rfl
  exact ⟨v,w⟩

theorem adjust (i : Mor G P) (m : i.Monic) (k : Fibrant R)
    {p : Mor P R} {q : Mor G R} (h : (G.maps R).cls (i.seq p).plain = (G.maps R).cls q.plain) :
    ∃ v : Mor P R, i.seq v = q := by
  obtain ⟨v,e⟩ := move (p := i.into R) (k.maps_kan m) (x := p.plain) (y := q.plain) h
  exact ⟨Mor.forget v,congrArg Mor.forget e⟩

theorem square (i : Mor G P) (m : i.Monic) (k : Fibrant R)
    (a : Mor G Q) (b : Mor P H) (c : Mor Q H) (w : c.Weak)
    (e : i.seq b = a.seq c) (q : Mor Q R) : ∃ p : Mor P R, i.seq p = a.seq q := by
  obtain ⟨u,t⟩ := (Mor.into_equiv w (Fibrant.strong k)).onto q.plain
  rw [← Mor.plain_forget u] at t
  apply adjust i m k (p := b.seq (Mor.forget u))
  change (G.maps R).cls ((i.seq b).seq (Mor.forget u)).plain = _
  rw [e]
  exact congrArg (a.into R).components t

end Adjustment

end Positive
end WeakUnits.Theta
