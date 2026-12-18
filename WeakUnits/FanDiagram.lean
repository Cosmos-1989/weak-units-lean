module
public import WeakUnits.PointedBlocks
public import WeakUnits.SplitDescent

@[expose] public section

/-! # From a freely anchored block to its fan of rays -/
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
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Bar.Diagram (NatMap)
open Bar.Diagram.Deform (along CartesianAlong)
variable (E : Diagram ord) (i : I)

def ray (v : Vtx n) : ord.Hom (1 : Nat) (n+1) := add.map (pick v)

theorem ray_natural (f : ord.Hom m n) (v : Vtx m) :
    ord.mul (ray v) (add.map f) = ray (atVertex f.val v) := (add.mul _ _).symm

abbrev entries (E : Diagram ord) (i : I) := E.reindex (coord i)
abbrev anchored (E : Diagram ord) (i : I) := (entries E i).reindex (expand I)

def drop : NatMap (anchored E i) (entries E i) :=
  Bar.Diagram.Deform.along (includeAll I) (entries E i)

def fan : NatMap (anchored E i) ((vertices i).power (E.obj (1 : Nat))) where
  val _ :=
    { app := fun t v => (E.res (ray v)).app t
      natural := fun u t => funext fun v => (E.res (ray v)).natural u t }
  natural f t := funext fun v => (E.comp (ray v) (add.map (f i)) t).trans
    (congrArg (fun a => (E.res a).app t) (ray_natural (f i) v))

def allRays (E : Diagram ord) (n : Nat) :
    Map (E.obj (n+1)) (Pasting.Families.pi (fun _ : Vtx n => E.obj (1 : Nat))) :=
  ⟨fun t v => (E.res (ray v)).app t,fun u t => funext fun v => (E.res (ray v)).natural u t⟩

theorem fan_equiv (k : ∀ n, KanObject (E.obj n)) (e : ∀ n, HEquiv (allRays E n)) :
    HEquiv ((anchored E i).eval (origin I)) := by
  have d := (fan E i).equiv (fun _ => k _) (fun _ => Pasting.Families.kan fun _ => k _) (fun j => e (j i))
  have w : (fan E i).onLimit.thenMap ((vertices i).look (E.obj (1 : Nat)) (origin I) (0 : Vtx 0)) =
      (anchored E i).eval (origin I) := by
    apply Map.ext
    intro n t
    have a : ray (0 : Vtx 0) = ord.one (1 : Nat) :=
      by
        apply Subtype.ext
        apply Arrow.ext
        intro j h
        change j ≤ 1 at h
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl|rfl <;> rfl
    exact (congrArg (fun u => (E.res u).app (((anchored E i).eval (origin I)).app t)) a).trans (E.unit _)
  rw [← w]
  exact d.comp (rays i (k _))


end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
