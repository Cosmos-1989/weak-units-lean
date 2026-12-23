module
public import WeakUnits.FreshElements

@[expose] public section

/-! # A relative simplicial replacement by strings of factorizations -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

structure Entry (D : Part P) (x : C.Obj) (n : Nat) where
  label : P.obj x
  trace : ¬ D.has label → Bar.String (factors D label) n

namespace Entry

theorem ext {s t : Entry D x n} (e : s.label = t.label)
    (u : ∀ h k, (s.trace h).post (presentations D s.label).forget =
      (t.trace k).post (presentations D t.label).forget)
    (v : ∀ h k, HEq (s.trace h).first.2.val (t.trace k).first.2.val) : s = t := by
  cases s with | mk a f =>
  cases t with | mk b g =>
  cases e
  suffices f = g by cases this; rfl
  funext h
  let M := presentations D a
  have same {p q : Bar.String (index D) n} {s : M.obj p.first} {t : M.obj q.first}
      (r : p = q) (d : HEq s.val t.val) : M.lift p s = M.lift q t := by
    subst q
    rw [show s = t from Subtype.ext (eq_of_heq d)]
  exact (M.recover (f h)).symm.trans
    ((same (u h h) (v h h)).trans (M.recover (g h)))

def change (u : Arrow m n) (s : Entry D x n) : Entry D x m :=
  ⟨s.label,fun h => (s.trace h).res u⟩

def pull (f : C.hom x y) (t : Entry D y n) : Entry D x n :=
  ⟨P.res f t.label,fun h => (t.trace (old_before f h)).post (precompose D f t.label)⟩

theorem unit (t : Entry D x n) : pull (C.unit x) t = t :=
  ext (P.ident t.label) (fun _ _ => rfl) (fun _ _ => heq_of_eq (C.left _))

theorem mul (f : C.hom x y) (g : C.hom y z) (t : Entry D z n) :
    pull f (pull g t) = pull (C.mul f g) t :=
  ext (P.comp f g t.label) (fun _ _ => rfl) (fun _ _ => heq_of_eq (C.assoc f g _).symm)

theorem old_ext {s t : Entry D x n} (e : s.label = t.label) (l : D.has s.label) :
    s = t :=
  ext e (fun h _ => (h l).elim) (fun h _ => (h l).elim)

end Entry

def resolution (D : Part P) : Pre C where
  obj x :=
    { obj := Entry D x
      act := Entry.change
      ident _ := rfl
      comp _ _ _ := rfl }
  act f := ⟨Entry.pull f,fun _ _ => rfl⟩
  ident := Entry.unit
  comp := Entry.mul

def project (D : Part P) : Transform (resolution D) P.const :=
  ⟨fun _ => ⟨Entry.label,fun _ _ => rfl⟩,fun _ _ => rfl⟩

end WeakUnits.Theta.Attachment
