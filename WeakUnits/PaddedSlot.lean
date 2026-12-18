module
public import WeakUnits.OuterTriangle

@[expose] public section

/-! # Section edges and their fibres in a padded suspension -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

namespace Square
open Outer.Action.Param (Sieve Slot)
open Repetition (ground)
open Pasting.Lifting (Qualified)
variable {p : Hom R (susp x)} {t : Hom (rep x 2) R}

def still (p : Hom R (susp x)) : Sieve R where
  has g := (g.outer.comp p.outer).last = (g.outer.comp p.outer).first
  stable f g h := by
    have e := constant_iff (mul g p) h
    change (f.outer.comp (mul g p).outer).last = (f.outer.comp (mul g p).outer).first
    rw [e]
    rfl

def outerFace (p : Hom R (susp x)) : Sieve R where
  has g := (still p).has g ∨ misses g.outer 1
  stable f _ h := h.imp (fun a => (still p).stable f a)
    (fun a _ hi => a _ (f.outer.bound _ hi))

theorem gives_slot (hp : Padded p) {w : Hom (susp x) R} (hw : mul w p = Theta.unit _)
    (D : Sieve R) (u : Below (still p) D) (l : D.has w)
    (m : ∀ {A} (f : Hom A R), D.has f → ¬ (still p).has f →
      (f.outer.comp p.outer).comp w.outer = f.outer) : Slot (still p) D w := by
  have inv {B} (g : Hom B (susp x)) : mul (mul g w) p = g :=
    ((assoc g w p).trans (congrArg (mul g) hw)).trans (Theta.right g)
  refine ⟨u,l,?_,?_,?_⟩
  · intro B g
    change (mul (mul g w) p).outer.last = (mul (mul g w) p).outer.first ↔ _
    rw [inv]
  · intro B g h y
    exact ⟨mul g p,hp.cancel (m g h y) (inv _)⟩
  intro B a b e
  exact (inv a).symm.trans ((congrArg (fun g => mul g p) e).trans (inv b))

theorem diagonal_slot (hp : Padded p) {w : Hom (susp x) R}
    (hw : mul w p = Theta.unit _) (h : R.len = 2)
    (v : w.outer.first = 0) (e : w.outer.last = 2) :
    Slot (still p) (outerFace p) w := by
  have at_zero : p.outer.atV w.outer.first (w.outer.bound _ _) = 0 :=
    congrArg (fun u => Hom.outer u |>.first) hw
  have at_two : p.outer.atV w.outer.last (w.outer.bound _ _) = 1 :=
    congrArg (fun u => Hom.outer u |>.last) hw
  refine gives_slot hp hw (outerFace p) (fun _ a => .inl a) (.inr ?miss) ?_
  case miss =>
    intro i hi
    change i ≤ 1 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact fun m => (by omega : w.outer.first ≠ 1) m
    exact fun m => (by omega : w.outer.last ≠ 1) m
  · intro A f a g
    apply Arrow.ext
    intro i hi
    have miss := a.resolve_left g i hi
    have b := f.outer.bound i hi
    have eq (a c : Nat) (l : a ≤ R.len) (r : c ≤ R.len) (o : a = c) :
        p.outer.atV a l = p.outer.atV c r := by subst c; rfl
    have eq' (a c : Nat) (l : a ≤ 1) (r : c ≤ 1) (o : a = c) :
        w.outer.atV a l = w.outer.atV c r := by subst c; rfl
    change w.outer.atV (p.outer.atV _ b) _ = _
    rcases (show f.outer.atV i hi = w.outer.first ∨ f.outer.atV i hi = w.outer.last by omega) with l|l
    · exact (eq' _ 0 _ _ ((eq _ _ b _ l).trans at_zero)).trans l.symm
    exact (eq' _ 1 _ _ ((eq _ _ b _ l).trans at_two)).trans l.symm


end Square

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
