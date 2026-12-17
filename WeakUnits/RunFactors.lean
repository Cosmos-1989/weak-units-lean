module
public import WeakUnits.RunLetters

@[expose] public section

/-! # A reduced arrow and its positive residual in the wreath product -/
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

theorem expand (f : Hom X Y) (g : Hom Y Z) (h : W.step.has g) :
    Expanded (u := f.outer) (r := g.outer) (F.colors (mul f g)) (F.colors f) := by
  intro i j k a b
  unfold colors
  erw [component f g i j k a b (compose_cross a b)]
  exact F.stable _ (h.2 _ _ _)

variable {u : Arrow X.len Y.len} {r : Arrow Y.len Z.len}

theorem residual (a : Support.Ordinal.Active u) (g : Entries X Z (u.comp r))
    (d : Entries X Y u)
    (q : ∀ i j l (h : Cross u i j) (w : Cross r j l),
      F.code (g i l (compose_cross h w)) = ⟨Y.slot j,d i j h⟩)
    (j l) (w : Cross r j l) :
    ∃ v : C.hom (Y.slot j) (Z.slot l), W.has v ∧
      ∀ i (h : Cross u i j), C.mul (d i j h) v = g i l (compose_cross h w) := by
  obtain ⟨i,h⟩ := Support.Ordinal.onto a j
  obtain ⟨v,b,e⟩ := (F.read _ (q i j l h w)).2
  refine ⟨v,b,?_⟩
  intro i' c
  obtain rfl := same_slot c h
  exact e

theorem from_division {k : Nat} (u : Arrow X.len k) (r : Arrow k Z.len)
    (a : Support.Ordinal.Active u) (b : Increasing r) (g : Entries X Z (u.comp r))
    (q : ∀ v, Occurs r v ↔ Mark (F.colors (Hom.mk (X := X) (Y := Z) _ g)) v) :
    ∃ Y, ∃ d : Hom X Y, ∃ v : Hom Y Z, F.Reduced d ∧ W.step.has v ∧
      mul d v = Hom.mk (X := X) (Y := Z) _ g := by
  obtain ⟨p,d,hd,w⟩ := F.heads a b g q
  let Y : Shape C := ⟨k,p⟩
  let H : Hom X Y := ⟨u,d⟩
  let z := F.residual (Y := Y) a g d w
  let V : Hom Y Z := ⟨r,fun j l h => (z j l h).choose⟩
  have pos : W.step.has V := ⟨b,fun j l h => (z j l h).choose_spec.1⟩
  have e : mul H V = Hom.mk (X := X) (Y := Z) _ g := by
    refine Hom.ext rfl ?_
    intro i l t s
    obtain ⟨j,h,c⟩ := split_cross (f := u) (g := r) s
    exact (component H V _ _ _ h c t).trans ((z j l c).choose_spec.2 i h)
  have m := F.expand H V pos
  have c : ∀ v, Occurs r v ↔ Mark (F.colors (mul H V)) v := by rw [e]; exact q
  exact ⟨Y,H,V,⟨a,hd,separated b m c⟩,pos,e⟩

theorem wreath_split (f : Hom X Z) :
    ∃ Y, ∃ d : Hom X Y, ∃ v : Hom Y Z, F.Reduced d ∧ W.step.has v ∧ mul d v = f := by
  obtain ⟨o,g⟩ := f
  obtain ⟨k,u,r,a,b,e,q⟩ := division (F.colors (Hom.mk (X := X) (Y := Z) o g))
  change u.comp r = o at e
  subst o
  exact F.from_division u r a b g q

end Forms
end Positive
end WeakUnits.Theta
