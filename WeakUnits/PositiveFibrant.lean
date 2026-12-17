module
public import WeakUnits.EnrichedKan

@[expose] public section

/-! # Positive restriction preserves injective fibrancy in the vertical Kan presentation -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

open Pasting (Simp Map)
variable (P : Space W) {Q R : Space W} {T : Pre C}

variable {P}

theorem range_sum (a : Mor P Q) {f : C.hom x y} (h : F.reduced f) (t : (Q.obj y).obj n) :
    ((F.map a).val x).range.has (m := n) (Entry.mk y f h t) ↔ (a.val y).range.has t := by
  constructor
  · rintro ⟨⟨z,g,u,s⟩,e⟩
    rw [F.on_sum] at e
    obtain ⟨rfl,b,k⟩ := Entry.mk.inj e
    obtain rfl := eq_of_heq b
    exact ⟨s,eq_of_heq k⟩
  rintro ⟨s,rfl⟩
  exact ⟨_,F.on_sum a h s⟩

open Vertical

theorem vertical_test (a : Mor P Q) (h : ∀ y, VerticalTest (a.val y)) (x) :
    VerticalTest ((F.map a).val x) := by
  intro K Z U kan p
  have enter (y) (f : C.hom x y) (u : F.reduced f) {n}
      (t : (product (Q.obj y).asSpace Z).obj n)
      (v : (box (a.val y).range.asPart U).holds t) :
      (box ((F.map a).val x).range.asPart U).holds (Entry.mk y f u t.1,t.2) :=
    v.imp_left (F.range_sum a u t.1).mpr
  let old (y) (f : C.hom x y) (u : F.reduced f) :
      Partial (box (a.val y).range.asPart U) K :=
    ⟨fun t v => p.val _ (enter y f u t v),fun b t v => p.nat b _ (enter y f u t v)⟩
  have g (y) (f : C.hom x y) (u : F.reduced f) := h y kan (old y f u)
  refine ⟨fun t => (g _ t.1.index t.1.reduced).choose (t.1.val,t.2),?_,?_⟩
  · intro m n b t
    exact (g _ t.1.index t.1.reduced).choose_spec.1 b (t.1.val,t.2)
  rintro n ⟨⟨y,f,u,t⟩,s⟩ w
  exact (g y f u).choose_spec.2 (t,s) (w.imp_left (F.range_sum a u t).mp)

end Forms

def Fibrant (R : Space W) :=
  ∀ {P Q : Space W} (a : Mor P Q), (∀ x n, Function.Injective (@(a.val x).app n)) →
    (∀ x, VerticalTest (a.val x)) → ∀ b : Mor P R, ∃ d : Mor Q R, a.seq d = b

theorem Forms.restrict_fibrant (H : Forms W) (t : InjectiveFibrant T) :
    Fibrant (restrict W T) := by
  intro P Q a h k b
  obtain ⟨u,v⟩ := t (H.map a) (H.mono a h) (H.vertical_test a k) (H.extend b)
  have e : a.seq (H.back u) = H.back ((H.map a).thenMap u) :=
    congrArg (fun c => Mor.seq c (arrow W u)) (H.back_extend (a.seq (H.eta Q))).symm
  exact ⟨H.back u,e.trans ((congrArg H.back v).trans (H.back_extend b))⟩

end Positive
end WeakUnits.Theta
