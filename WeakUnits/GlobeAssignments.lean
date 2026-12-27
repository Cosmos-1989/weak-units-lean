module
public import WeakUnits.GlobeSegal
public import WeakUnits.InertCore

@[expose] public section

/-! # All inert generating globes and their incident faces -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}

structure Faces (W : Wide C) where
  system : Support C
  origin : system.globe C.pt
  mem : ∀ {x y} (f : C.hom x y), system.inert f → W.has f

def Faces.step (R : Faces W) : Faces W.step where
  system := R.system.wreathSystem
  origin := pt_globe _
  mem _ h := Positive.inert (S := R.system) R.mem h

def levels (d : Nat) : Faces (site d) :=
  ⟨Support.thetaSystem d,Disks.point d,inert_mem d⟩

variable {R : Faces W} {g b : C.Obj}

structure Assignment (R : Faces W) (P : Space W) (x : C.Obj) (n : Nat) where
  val : ∀ {g} (_l : R.system.globe g) (f : C.hom g x), R.system.inert f → (P.obj g).obj n
  compat : ∀ {g b} (l : R.system.globe g) (k : R.system.globe b)
      (p : C.hom b g) (f : C.hom g x) (u : R.system.inert p) (v : R.system.inert f),
    (P.act p (R.mem p u)).app (val l f v) = val k (C.mul p f) (R.system.inert_mul u v)

namespace Assignment

theorem ext {s t : Assignment R P x n} (e : ∀ {g} (l : R.system.globe g)
    (f : C.hom g x) (k : R.system.inert f), s.val l f k = t.val l f k) : s = t := by
  cases s
  cases t
  cases funext fun g => funext fun l => funext fun f => funext (e (g := g) l f)
  rfl

theorem at_eq (t : Assignment R P x n) {l : R.system.globe g} {f p : C.hom g x}
    {u : R.system.inert f} {v : R.system.inert p} (h : f = p) :
    t.val l f u = t.val l p v := by subst p; rfl

def data (R : Faces W) (P : Space W) (x : C.Obj) : Simp where
  obj := Assignment R P x
  act a t :=
    { val := fun {g} l f k => (P.obj g).act a (t.val l f k)
      compat := fun l k p f u v => ((P.act p (R.mem p u)).natural a _).trans
        (congrArg ((P.obj _).act a) (t.compat l k p f u v)) }
  ident _ := ext fun _ _ _ => (P.obj _).ident _
  comp a b _ := ext fun _ _ _ => (P.obj _).comp a b _

def read (R : Faces W) (P : Space W) (x : C.Obj) : Map (P.obj x) (data R P x) where
  app t :=
    { val := fun _ f k => (P.act f (R.mem f k)).app t
      compat := fun _ _ p f u v => P.comp p f (R.mem p u) (R.mem f v) t }
  natural u t := ext fun _ f k => (P.act f (R.mem f k)).natural u t

end Assignment

/-- The comparison also records the outer boundary of every entry.
This condition is needed when the column is glued to its neighbours. -/
structure Presentation (R : Faces W) {P : Space W} {Z : Simp}
    (B : Boundary P Z) (x : C.Obj) (L : Reading (B.level x)) where
  project : Map (Assignment.data R P x) L.cells.space
  one : ∀ n, Function.Injective (@project.app n)
  onto : ∀ n (z : L.cells.space.obj n), ∃ t, project.app t = z
  outer : ∀ {n} (t : Assignment R P x n) {g} (h : R.system.globe g)
    (f : C.hom g x) (k : R.system.inert f),
    (B.proj g).app (t.val h f k) = L.cells.proj.app (project.app t)
  direct : (Assignment.read R P x).thenMap project = L.read.map

end Globes
end
end WeakUnits.Theta.Positive
