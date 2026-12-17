module
public import WeakUnits.NerveInterval

@[expose] public section

/-! # Diagonal nerves and augmentations of simplicial categories -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

structure System where
  cat : Nat → Category.{0,0}
  act : ∀ {m n}, Arrow m n → Fun (cat n) (cat m)
  unit : ∀ n, act (Arrow.ident n) = ident (cat n)
  comp : ∀ {k m n} (u : Arrow k m) (v : Arrow m n), seq (act v) (act u) = act (u.comp v)

namespace System
variable (D : System)

def diag : Simp where
  obj n := String (D.cat n) n
  act u p := (p.res u).post (D.act u)
  ident := by
    intro m p
    rw [D.unit]
    rfl
  comp := by
    intro k m n u v p
    change (p.res (u.comp v)).post (seq (D.act v) (D.act u)) = _
    rw [D.comp]

end System

structure Augment (D : System) (Y : Simp) where
  label : ∀ {n}, (D.cat n).Obj → Y.obj n
  same : ∀ {n} {i j : (D.cat n).Obj}, (D.cat n).Hom i j → label i = label j
  natural : ∀ {m n} (u : Arrow m n) (i : (D.cat n).Obj),
    label ((D.act u).obj i) = Y.act u (label i)

variable {D : System} {Y : Simp}

namespace Augment
variable (A : Augment D Y)

def project : Map D.diag Y where
  app p := A.label (p.obj 0 (Nat.zero_le _))
  natural u p := (A.natural u _).trans (congrArg (Y.act u)
    (A.same (p.hom 0 _ (Nat.zero_le _) (u.bound 0 _))).symm)

theorem value (p : String (D.cat n) n) (i hi) :
    A.label (p.obj i hi) = A.project.app p := (A.same (p.hom 0 i (Nat.zero_le _) hi)).symm

structure Split where
  base : ∀ {n}, Y.obj n → (D.cat n).Obj
  over : ∀ {n} (s : Y.obj n), A.label (base s) = s
  natural : ∀ {m n} (u : Arrow m n) (s : Y.obj n), base (Y.act u s) = (D.act u).obj (base s)
  initial : ∀ {n} (x : (D.cat n).Obj),
    ∃ f : (D.cat n).Hom (base (A.label x)) x, ∀ g, g = f

end Augment
end WeakUnits.Bar
