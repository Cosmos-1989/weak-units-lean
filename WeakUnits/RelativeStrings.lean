module
public import WeakUnits.PresentationEntry
public import WeakUnits.EnrichedAttachment

@[expose] public section

/-! # Simplicial replacement retaining the string at the principal section -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}

/-- The old part B is kept discrete. All labels outside B, even those
in D, carry a string indexed by sections outside D. -/
structure RelativeEntry (B D : Part P) (x : C.Obj) (n : Nat) where
  label : P.obj x
  trace : ¬ B.has label → Bar.String (factors D label) n

namespace RelativeEntry

theorem same {s t : RelativeEntry B D x n} (e : s.label = t.label)
    (r : ∀ h k, HEq (s.trace h) (t.trace k)) : s = t := by
  cases s
  cases t
  cases e
  exact congrArg (RelativeEntry.mk _) (funext fun h => eq_of_heq (r h h))

theorem ext {s t : RelativeEntry B D x n} (e : s.label = t.label)
    (u : ∀ h k, (s.trace h).post (presentations D s.label).forget =
      (t.trace k).post (presentations D t.label).forget)
    (v : ∀ h k, HEq (s.trace h).first.2.val (t.trace k).first.2.val) : s = t := by
  cases s with | mk a f =>
  cases t with | mk b g =>
  cases e
  let M := presentations D a
  have eq {p q : Bar.String (index D) n} {s : M.obj p.first} {t : M.obj q.first}
      (r : p = q) (d : HEq s.val t.val) : M.lift p s = M.lift q t := by
    subst q
    rw [show s = t from Subtype.ext (eq_of_heq d)]
  refine same ?_ ?_
  · rfl
  exact fun h k => heq_of_eq ((M.recover (f h)).symm.trans
    ((eq (u h k) (v h k)).trans (M.recover (g k))))

theorem old_ext {s t : RelativeEntry B D x n} (e : s.label = t.label) (l : B.has s.label) :
    s = t :=
  same e (fun h _ => (h l).elim)

def change (u : Arrow m n) (s : RelativeEntry B D x n) : RelativeEntry B D x m :=
  ⟨s.label,fun h => (s.trace h).res u⟩

def pull (f : C.hom x y) (t : RelativeEntry B D y n) : RelativeEntry B D x n :=
  ⟨P.res f t.label,fun h => (t.trace (old_before f h)).post (precompose D f t.label)⟩

theorem unit (t : RelativeEntry B D x n) : pull (C.unit x) t = t :=
  ext (P.ident t.label) (fun _ _ => rfl) (fun _ _ => heq_of_eq (C.left _))

theorem mul (f : C.hom x y) (g : C.hom y z) (t : RelativeEntry B D z n) :
    pull f (pull g t) = pull (C.mul f g) t :=
  ext (P.comp f g t.label) (fun _ _ => rfl) (fun _ _ => heq_of_eq (C.assoc f g _).symm)

end RelativeEntry

def partialResolution (B D : Part P) : Pre C where
  obj x :=
    { obj := RelativeEntry B D x
      act := RelativeEntry.change
      ident _ := rfl
      comp _ _ _ := rfl }
  act f := ⟨RelativeEntry.pull f,fun _ _ => rfl⟩
  ident := RelativeEntry.unit
  comp := RelativeEntry.mul

end WeakUnits.Theta.Attachment
