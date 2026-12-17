module
public import WeakUnits.TensorAdjunction

@[expose] public section

/-! # Simplicial homotopies and homotopy equivalences without a fibrancy hypothesis -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t,
    run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x

variable {a b c : Map X Y}

def Homotopy.pre (H : Homotopy a b) (p : Map K X) :
    Homotopy (p.thenMap a) (p.thenMap b) where
  run t u := H.run (p.app t) u
  natural u t v := by rw [p.natural,H.natural]
  start _ := H.start _
  finish _ := H.finish _

def Homotopy.post (H : Homotopy a b) (p : Map Y Z) :
    Homotopy (a.thenMap p) (b.thenMap p) where
  run t u := p.app (H.run t u)
  natural u t v := by rw [H.natural,p.natural]
  start _ := congrArg p.app (H.start _)
  finish _ := congrArg p.app (H.finish _)

inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c

namespace Homotopic

theorem refl (a : Map X Y) : Homotopic a a :=
  .step ⟨fun x _ => a.app x,fun u x _ => a.natural u x,fun _ => rfl,fun _ => rfl⟩

theorem of_eq (h : a = b) : Homotopic a b := h ▸ refl a

theorem pre (h : Homotopic a b) (p : Map K X) : Homotopic (p.thenMap a) (p.thenMap b) := by
  induction h with
  | step e => exact .step (e.pre p)
  | symm _ e => exact .symm e
  | trans _ _ e k => exact .trans e k

theorem post (h : Homotopic a b) (p : Map Y Z) : Homotopic (a.thenMap p) (b.thenMap p) := by
  induction h with
  | step e => exact .step (e.post p)
  | symm _ e => exact .symm e
  | trans _ _ e k => exact .trans e k

end Homotopic

def HEquiv (a : Map X Y) := ∃ g : Map Y X,
  Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)

namespace HEquiv
variable {f : Map X Y} {g : Map Y Z}

theorem of_iso (e : SimpIso X Y) : HEquiv e.to :=
  ⟨e.inv,.of_eq (Map.ext e.left),.of_eq (Map.ext e.right)⟩

theorem of_contract (s : Contraction f) : HEquiv f :=
  ⟨s.sectionMap,.step ⟨s.run,s.natural,s.start,s.finish⟩,.of_eq (Map.ext s.right)⟩

theorem of_trivial (t : TrivialFibration f) : HEquiv f :=
  of_contract (Classical.choice (TrivialFibration.contracts t))

theorem comp (a : HEquiv f) (b : HEquiv g) : HEquiv (f.thenMap g) := by
  obtain ⟨i,l,r⟩ := a
  obtain ⟨j,u,v⟩ := b
  exact ⟨j.thenMap i,((u.pre f).post i).trans l,((r.pre j).post g).trans v⟩

theorem transport (e : Homotopic a b) (k : HEquiv a) : HEquiv b := by
  obtain ⟨i,l,r⟩ := k
  exact ⟨i,(e.symm.post _).trans l,(e.symm.pre _).trans r⟩

theorem cancel_left (a : HEquiv f) (t : HEquiv (f.thenMap g)) : HEquiv g := by
  obtain ⟨i,l,r⟩ := a
  exact transport (r.post g) (comp (f := i) ⟨f,r,l⟩ t)

theorem cancel_right (b : HEquiv g) (t : HEquiv (f.thenMap g)) : HEquiv f := by
  obtain ⟨i,l,r⟩ := b
  exact transport (l.pre f) (comp t (g := i) ⟨g,r,l⟩)

end HEquiv
end WeakUnits.Pasting
