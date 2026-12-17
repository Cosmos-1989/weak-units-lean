module
public import WeakUnits.VertexIntervals

@[expose] public section

/-! # Adjoining a new first vertex in every injective simplicial coordinate -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

def suc (f : Arrow m n) : Arrow (m+1) (n+1) where
  atV
    | 0,_ => 0
    | i+1,h => f.atV i (Nat.le_of_succ_le_succ h) + 1
  bound i h := by
    cases i
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (f.bound _ _)
  mono i j hi hj h := by
    cases i
    · exact Nat.zero_le _
    cases j
    · contradiction
    exact Nat.succ_le_succ (f.mono _ _ _ _ (Nat.le_of_succ_le_succ h))

theorem suc_ident (n) : suc (Arrow.ident n) = Arrow.ident (n+1) :=
  Arrow.ext fun i h => by cases i <;> rfl

theorem suc_comp (f : Arrow m n) (g : Arrow n k) :
    suc (f.comp g) = (suc f).comp (suc g) :=
  Arrow.ext fun i h => by cases i <;> rfl

theorem suc_inc {f : Arrow m n} (h : Increasing f) : Increasing (suc f) := by
  intro i j hi hj l
  cases j
  · contradiction
  cases i
  · exact Nat.zero_lt_succ _
  exact Nat.succ_lt_succ (h _ _ _ _ (Nat.lt_of_succ_lt_succ l))

def shift (n) : Arrow n (n+1) :=
  ⟨fun i _ => i+1,fun _ h => Nat.succ_le_succ h,fun _ _ _ _ e => Nat.succ_le_succ e⟩

structure Cone (V : Wide D) where
  add : Index V V
  west : ∀ x, D.hom x (add.obj x)
  east : ∀ x, D.hom D.pt (add.obj x)
  west_pos : ∀ x, V.has (west x)
  east_pos : ∀ x, V.has (east x)
  natural : ∀ {x y} (f : D.hom x y), D.mul f (west y) = D.mul (west x) (add.map f)
  same : ∀ {x y} (f : D.hom x y), D.mul (east x) (add.map f) = east y

def Cone.next (c : Cone V) : Cone (inj V) where
  add :=
    { obj := fun t => (t.1+1,c.add.obj t.2)
      map := fun f => (suc f.1,c.add.map f.2)
      ident := fun t => Prod.ext (suc_ident _) (c.add.ident t.2)
      comp := fun f g => Prod.ext (suc_comp f.1 g.1) (c.add.comp f.2 g.2)
      keep := fun h => ⟨suc_inc h.1,c.add.keep h.2⟩ }
  west t := (shift t.1,c.west t.2)
  east t := (Arrow.pick (0 : Fin (t.1+2)),c.east t.2)
  west_pos t := ⟨fun _ _ _ _ h => Nat.succ_lt_succ h,c.west_pos t.2⟩
  east_pos t := ⟨Increasing.of_hits fun i => Fin.elim0 i,c.east_pos t.2⟩
  natural f := Prod.ext rfl (c.natural f.2)
  same f := Prod.ext rfl (c.same f.2)

def cone : (n : Nat) → Cone (axes n)
  | 0 => ⟨⟨⟨id,fun t => t,fun _ => rfl,fun _ _ => rfl⟩,fun h => h⟩,
      fun _ => (),fun _ => (),fun _ => trivial,fun _ => trivial,fun _ => rfl,fun _ => rfl⟩
  | n+1 => (cone n).next

end Rect
end Positive
end WeakUnits.Theta
