module
public import WeakUnits.FibreFamily

@[expose] public section

/-! # A covering between two conical preorders is an order isomorphism -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {A B : Thin} {p : Map A B} {x y z : A.Obj} {b c : B.Obj}

namespace Lifts
variable (H : Lifts p)


theorem top (b : B.Obj) : (cone B).le (some b) none := True.intro

include H in
theorem bijective (u : Conical A) (v : Conical B) :
    Function.Injective p.app ∧ Function.Surjective p.app := by
  obtain ⟨G,r⟩ := continued v H.family
  have l (b : B.Obj) (a : A.Obj) : G.live (some b) a ↔ H.family.live b a := by
    change (G.val (thenMap (constant (ordinal 0) b) (base B))).atPair 0 0 a a ↔ _
    rw [r]; rfl
  have f (x : A.Obj) := G.move (top (p.app x)) ((l _ _).mpr (H.vertex x))
  let t (x) := (f x).choose
  have h (x) : G.edge (top (p.app x)) x (t x) := (f x).choose_spec
  have law (x y : A.Obj) (e : A.le x y) : t x = t y := by
    have g : G.edge (x := some (p.app x)) (y := some (p.app y)) (show (cone B).le (some (p.app x)) (some (p.app y)) from p.mono e) x y := by
      have k : pair (B := cone B) (x := some (p.app x)) (y := some (p.app y)) (show (cone B).le (some (p.app x)) (some (p.app y)) from p.mono e) =
          thenMap (pair (p.mono e)) (base B) := by
        apply map_eq
        intro i
        change (if (i : Fin 2).val = 0 then some (p.app x) else some (p.app y)) =
          some (if i.val = 0 then p.app x else p.app y)
        by_cases a : (i : Fin 2).val = 0 <;> simp [a]
      unfold Family.edge
      rw [k,r]
      exact H.along e
    exact G.right (h x) (G.mul g (h y))
  obtain ⟨z,d⟩ := vertices u t law
  have fibre (x) : G.edge (top (p.app x)) x z := d x ▸ h x
  constructor
  · intro x y e
    have i := fibre x
    rw [e] at i
    exact G.left i (fibre y)
  intro b
  obtain ⟨x⟩ := inhabited u
  obtain ⟨y,k⟩ := G.back (top b) (G.stop (fibre x))
  exact ⟨y,H.under ((l _ _).mp (G.start k))⟩

include H in
theorem reflects (u : Conical A) (v : Conical B) (x y) :
    A.le x y ↔ B.le (p.app x) (p.app y) := by
  refine ⟨p.mono,fun e => ?_⟩
  obtain ⟨z,h,k⟩ := H.up x _ e
  cases (H.bijective u v).1 h
  exact k
end Lifts
end Covering
end WeakUnits.Join
