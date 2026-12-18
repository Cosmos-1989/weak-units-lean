module
public import WeakUnits.MarkedTransport

@[expose] public section

/-! # A marked horn determines invertibility on every missing time edge -/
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

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

open Pasting.Horn (horn)
open Outer.Action (is_product is_second is_first)

def pass (z : ((obj G T).obj m).obj 0) (g : G.obj (pt C)) (v : Arrow 1 m) :=
  Invertible (ground T) ((run g v).app z)

theorem time_triangle (z : ((obj G T).obj m).obj 0) (g : G.obj (pt C))
    {v w y : Arrow 1 m} (a : v.last = w.first) (b : y.first = v.first) (c : y.last = w.last) :
    Outer.Tri T ((run g v).app z) ((run g w).app z) ((run g y).app z) := by
  let t := Strings.triangle v.first v.last w.last v.first_le
    (Nat.le_trans (Nat.le_of_eq a) w.first_le) w.last_le
  let d : (times G m).obj (rep C.pt 2) := (G.res ((wreath C).last _) g,t)
  have side (j : Side) (q : Arrow 1 m) (h : (leg C.pt j).outer.comp t = q) :
      (Outer.legMap T j).app (z.val d trivial) = (run g q).app z := by
    refine (z.natural (leg C.pt j) d trivial).symm.trans (z.congr _ _ (Prod.ext ?_ h))
    exact (G.comp (leg C.pt j) _ g).trans (congrArg (fun u => G.res u g) ((wreath C).unique _))
  exact ⟨z.val d trivial,side .fst _ (arrow_ext rfl rfl),
    side .snd _ (arrow_ext a rfl),side .out _ (arrow_ext b.symm c.symm)⟩

theorem touches {v : Arrow 1 m} (h : 2 ≤ m) (x : v.first = i ∨ v.last = i) :
    (horn m i).has v := by
  have r : ∃ j, j ≤ m ∧ j ≠ v.first ∧ j ≠ v.last := by
    by_cases a : v.first = 0 ∨ v.last = 0
    · by_cases b : v.first = 1 ∨ v.last = 1
      · exact ⟨2,by omega,by omega,by omega⟩
      exact ⟨1,by omega,by omega,by omega⟩
    exact ⟨0,by omega,by omega,by omega⟩
  obtain ⟨j,l,a,b⟩ := r
  refine ⟨j,l,by omega,?_⟩
  intro k hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact Ne.symm a
  exact Ne.symm b

theorem all_edges (k : SegalFibrant B₀.wreathSystem T) (h : 2 ≤ m) (w : i ≤ m)
    (z : ((obj G T).obj m).obj 0) (g : G.obj (pt C))
    (p : ∀ v, (horn m i).has v → pass z g v) (v : Arrow 1 m) : pass z g v := by
  have d := Boundary.good k (outer C)
  have l := v.first_le
  by_cases e : i ≤ v.first
  · let b := endpoints i v.first e (v.bound _ _)
    let y := endpoints i v.last (Nat.le_trans e l) v.last_le
    exact is_second d (time_triangle z g (v := b) (w := v) (y := y) rfl rfl rfl)
      (p b (touches h (.inl rfl))) (p y (touches h (.inl rfl)))
  have r : v.first ≤ i := by omega
  let b := endpoints v.first i r w
  by_cases a : i ≤ v.last
  · let y := endpoints i v.last a v.last_le
    exact is_product d (time_triangle z g (v := b) (w := y) (y := v) rfl rfl rfl)
      (p b (touches h (.inr rfl))) (p y (touches h (.inl rfl)))
  let y := endpoints v.last i (by omega) w
  exact is_first d (time_triangle z g (v := v) (w := y) (y := b) rfl rfl rfl)
    (p y (touches h (.inr rfl))) (p b (touches h (.inr rfl)))

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
