module
public import WeakUnits.PrismOrdinals

@[expose] public section

/-! # Each maximal piece of the prism is a padded representable -/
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

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

structure Tile (S : Shape C) (j : Nat) where
  obj : Shape C
  proj : Hom obj S
  tick : Arrow obj.len 1
  padded : Padded proj
  above : Above j proj tick
  left : Left j proj tick
  index : ∀ i h, proj.outer.atV i h + tick.atV i h = i
  length : obj.len = S.len+1

def tile (S : Shape C) (h : j ≤ S.len) : Tile S j := by
  apply Classical.choice
  obtain ⟨a,p,w,z⟩ := exact_padding S (duplicate S.len j) (onto h)
  refine ⟨⟨⟨S.len+1,a⟩,p,time _ j,w,?_,?_,?_,rfl⟩⟩
  · intro i hi d
    rw [z]
    simp only [duplicate,time] at d ⊢
    split at d <;> split <;> omega
  · intro i hi d
    rw [z]
    simp only [duplicate,time] at d ⊢
    split at d <;> split <;> omega
  intro i hi
  rw [z]
  exact add_time h _ _

namespace Tile
variable (P : Tile S j) {f : Hom A S} {t : Arrow A.len 1}

theorem unique {g r : Hom A P.obj} (e : mul g P.proj = mul r P.proj)
    (l : g.outer.comp P.tick = r.outer.comp P.tick) : g = r := by
  apply P.padded.cancel _ e
  apply Arrow.ext
  intro i hi
  have x := congrArg (fun q : Hom A S => q.outer.atV i hi) e
  have y := congrArg (fun q : Arrow A.len 1 => q.atV i hi) l
  exact (P.index _ (g.outer.bound i hi)).symm.trans (((congrArg (· + (g.outer.comp P.tick).atV i hi) x).trans
    (congrArg ((mul r P.proj).outer.atV i hi + ·) y)).trans (P.index _ (r.outer.bound i hi)))

def coords (P : Tile S j) (f : Hom A S) (t : Arrow A.len 1) : Arrow A.len P.obj.len where
  atV i hi := f.outer.atV i hi + t.atV i hi
  bound i hi := P.length.symm ▸ Nat.add_le_add (f.outer.bound i hi) (t.bound i hi)
  mono i k hi hk v := Nat.add_le_add (f.outer.mono i k hi hk v) (t.mono i k hi hk v)

theorem component (h : Above j f t) (l : Left j f t) (i) (v : i ≤ A.len) :
    let a := (P.coords f t).atV i v
    let b := (P.coords f t).bound i v
    P.proj.outer.atV a b = f.outer.atV i v ∧ P.tick.atV a b = t.atV i v := by
  let a := (P.coords f t).atV i v
  let b := (P.coords f t).bound i v
  have h₁ := P.above a b
  have h₂ := P.left a b
  have e : P.proj.outer.atV a b + P.tick.atV a b = f.outer.atV i v + t.atV i v := P.index a b
  have k := P.tick.bound a b
  have r := t.bound i v
  have q := h i v
  have u := l i v
  change P.proj.outer.atV a b = f.outer.atV i v ∧ P.tick.atV a b = t.atV i v
  rcases (show P.tick.atV a b = 0 ∨ P.tick.atV a b = 1 by omega) with u₁|u₁ <;>
    rcases (show t.atV i v = 0 ∨ t.atV i v = 1 by omega) with u₂|u₂
  · exact ⟨by omega,by omega⟩
  · have := h₂ u₁
    have := q u₂
    omega
  · have := h₁ u₁
    have := u u₂
    omega
  exact ⟨by omega,by omega⟩

theorem represent (h : Above j f t) (l : Left j f t) :
    ∃ g : Hom A P.obj, mul g P.proj = f ∧ g.outer.comp P.tick = t := by
  obtain ⟨g,w,e⟩ := P.padded.cartesian (P.coords f t) f
    (Arrow.ext fun i v => (P.component h l i v).1)
  exact ⟨g,e,w.symm ▸ (show (P.coords f t).comp P.tick = t from
    Arrow.ext fun i v => (P.component h l i v).2)⟩

end Tile

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
