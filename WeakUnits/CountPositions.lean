module
public import WeakUnits.TopPosition

@[expose] public section

/-! # Positive total count detects the presence of a highest cell -/
namespace WeakUnits.Interval
open Theta Theta.Site
variable {C : Type} {A : Category C} {n : Nat}

structure Tally (A : Category C) where
  val : C → Nat
  zero : ∀ u, A.Idle u → val u = 0
  plus : ∀ {a b c}, A.Seq a b c → val c = val a + val b

def Length.tally (L : Length A) : Tally A :=
  ⟨L.rank,fun x => (L.zero x).mpr,fun h => L.add h⟩

def Valuation.tally (V : Valuation A) (f : Weight → Nat) (zero : f Weight.nil = 0)
    (add : ∀ x y, f (x.plus y) = f x + f y) : Tally A where
  val a := f (V.score a)
  zero x h := by rw [(V.zero x).mpr h,zero]
  plus h := by rw [V.plus h,add]

theorem Tally.empty (K : Tally A) (p : Chain A n) :
    K.val p.total = 0 ↔ ∀ i, K.val (p.edge i) = 0 := by
  constructor
  · intro h i
    have u := K.plus (p.cut i.val (Nat.le_of_lt i.isLt))
    have v := K.plus (p.join i.val (i.val+1) n (Nat.le_succ _) i.isLt (Nat.le_refl _))
    unfold Chain.edge
    omega
  intro h
  have t (j) (hj : j ≤ n) : K.val (p.part 0 j (Nat.zero_le _) hj) = 0 := by
    induction j with
    | zero => exact K.zero _ (p.idle _ _)
    | succ j ih =>
      rw [K.plus (p.join 0 j (j+1) (Nat.zero_le _) (Nat.le_succ _) hj),
        ih (Nat.le_of_lt hj),Nat.zero_add]
      exact h ⟨j,hj⟩
  exact t _ _

theorem Length.empty (L : Length A) (p : Chain A n) (h : n = 0) :
    L.rank p.total = 0 := by
  subst n
  exact (L.zero _).mpr (p.idle 0 (Nat.le_refl _))

theorem Length.empty_iff (L : Length A) (p : Chain A n) (h : p.Positive) :
    L.rank p.total = 0 ↔ n = 0 := ⟨fun e => L.directed p h ((L.zero _).mp e),L.empty p⟩

end WeakUnits.Interval

namespace WeakUnits.Rewriting
open Theta Collapse Interval Stack Strict3
variable {P : Rules} {Z : Three P}

theorem empty_plane {X : Stack.Board} (p : Label (free P).stack X) :
    Cell.count p.base.total = 0 ↔ ∀ i, Cell.count (p.string i).total = 0 := by
  let K := (outerPlane P).tally Site.Weight.middle rfl (fun _ _ => rfl)
  exact (K.empty p.base).trans (forall_congr' fun i => by rw [p.base_edge]; rfl)

theorem empty_space {Y : Roof} (p : (strict Z).Sheet Y) :
    Cell3.count p.principal = 0 ↔ ∀ i j, Cell3.count ((p.side i).string j).total = 0 := by
  let K := (outerSpace Z).tally Site.Weight.top rfl (fun _ _ => rfl)
  let M := (middleSpace Z).tally Site.Weight.top rfl (fun _ _ => rfl)
  refine (K.empty p.down.base).trans (forall_congr' fun i => ?_)
  rw [p.down.base_edge]
  exact (M.empty (p.side i).base).trans (forall_congr' fun j => by erw [(p.side i).base_edge j]; rfl)

namespace Computad
variable (C : Computad Z)

theorem located₂ : C.grade₂.Located := by
  intro x p h
  apply Classical.byContradiction
  intro k
  let q : C.Face₂ x := p
  apply h
  apply (empty_plane q.panel).mpr
  intro i
  exact (planeLength P).empty _ (Nat.eq_zero_of_not_pos fun t => k ⟨i,⟨⟨0,t⟩,trivial⟩⟩)

theorem located₃ : C.grade₃.Located := by
  intro y p h
  apply Classical.byContradiction
  intro k
  let q : C.Face₃ y := p
  apply h
  apply (empty_space q.sheet).mpr
  intro i j
  exact (topLength Z).empty _ (Nat.eq_zero_of_not_pos fun t => k ⟨i,j,⟨0,t⟩,trivial⟩)

theorem height₂ {X : Stack.Board} (p : C.Face₂ X)
    (h : Nondegenerate (Support.thetaSystem 2) C.nerve₂ (x := X) p) :
    ¬ C.grade₂.lower.has (x := X) p ↔ Tall 2 X := by
  refine ⟨fun v => C.located₂ _ v,?_⟩
  rintro ⟨i,j,_⟩ k
  have t := (Label.reduced (planeLength P).directed (p := p.panel)).mp
    ((Enriched.Boundary.Based.nondegenerate (thetaClosed 1) (p := p)).mp h)
  have e := ((planeLength P).empty_iff _ (t.2 i)).mp ((empty_plane p.panel).mp k i)
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt e)

theorem height₃ {Y : Roof} (p : C.Face₃ Y)
    (h : Nondegenerate (Support.thetaSystem 3) C.nerve₃ (x := Y) p) :
    ¬ C.grade₃.lower.has (x := Y) p ↔ Tall 3 Y := by
  refine ⟨fun v => C.located₃ _ v,?_⟩
  rintro ⟨i,j,l,_⟩ k
  have t := space_positive.mp ((Enriched.Boundary.Based.nondegenerate
    (thetaClosed 2) (p := p)).mp h)
  have e := ((topLength Z).empty_iff _ (t.2.2 i j)).mp ((empty_space p.sheet).mp k i j)
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq l.isLt e)

end Computad
end WeakUnits.Rewriting
