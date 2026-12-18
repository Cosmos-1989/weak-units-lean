module
public import WeakUnits.EnrichedAttachment

@[expose] public section

/-! # Enriched extension along the union of a sequence of simplicial subobjects -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

structure Exhaustion (X : Pre C) where
  part : Nat → Pre C
  step : ∀ n, Transform (part n) (part (n+1))
  inc : ∀ n, Transform (part n) X
  comm : ∀ n, (step n).thenMap (inc (n+1)) = inc n
  mono : ∀ n, Mono (inc n)
  cover : ∀ {x m} (t : (X.obj x).obj m), ∃ n, ∃ s, ((inc n).val x).app s = t

namespace Exhaustion
variable (F : Exhaustion X)

theorem glue (s : ∀ n, Transform (F.part n) Y)
    (r : ∀ n, (F.step n).thenMap (s (n+1)) = s n) :
    ∃ f : Transform X Y, ∀ n, (F.inc n).thenMap f = s n := by
  have same {x m} (i j : Nat) (p : ((F.part i).obj x).obj m) (q : ((F.part j).obj x).obj m)
      (u : ((F.inc i).val x).app p = ((F.inc j).val x).app q) :
      ((s i).val x).app p = ((s j).val x).app q := by
    have grow (i j : Nat) (h : i ≤ j) (v : ((F.part i).obj x).obj m) :
        ∃ w, ((F.inc j).val x).app w = ((F.inc i).val x).app v ∧
          ((s j).val x).app w = ((s i).val x).app v := by
      induction h with
      | refl => exact ⟨v,rfl,rfl⟩
      | @step j _ ih =>
        obtain ⟨w,a,b⟩ := ih
        exact ⟨_,(apply_eq (F.comm j) w).trans a,(apply_eq (r j) w).trans b⟩
    obtain ⟨v,a,b⟩ := grow i _ (Nat.le_max_left i j) p
    obtain ⟨w,l,k⟩ := grow j _ (Nat.le_max_right i j) q
    exact b.symm.trans ((congrArg ((s _).val x).app
      (F.mono _ _ _ (a.trans (u.trans l.symm)))).trans k)
  let val {x m} (t : (X.obj x).obj m) :=
    ((s (F.cover t).choose).val x).app (F.cover t).choose_spec.choose
  have atPart {x m} (n : Nat) (t : ((F.part n).obj x).obj m) :
      val (((F.inc n).val x).app t) = ((s n).val x).app t :=
    same _ _ _ _ (F.cover _).choose_spec.choose_spec
  refine ⟨⟨fun x => ⟨val,?_⟩,?_⟩,fun n => Transform.ext fun _ _ t => atPart n t⟩
  · intro m k u t
    obtain ⟨n,v,rfl⟩ := F.cover t
    rw [← ((F.inc n).val x).natural,atPart,atPart,((s n).val x).natural]
  intro x y m g t
  change val _ = (Y.act g).app (val t)
  obtain ⟨n,v,rfl⟩ := F.cover t
  rw [← (F.inc n).natural,atPart,atPart,(s n).natural]

theorem lifts {p : Transform Y T} (h : ∀ n, Lifts (F.step n) p) : Lifts (F.inc 0) p := by
  intro a b u
  let Sol n := {s : Transform (F.part n) Y // s.thenMap p = (F.inc n).thenMap b}
  have next (n : Nat) (s : Sol n) : ∃ t : Sol (n+1), (F.step n).thenMap t.val = s.val := by
    obtain ⟨t,v,w⟩ := h n s.val ((F.inc (n+1)).thenMap b)
      (s.property.trans (congrArg (fun g => g.thenMap b) (F.comm n).symm))
    exact ⟨⟨_,w⟩,v⟩
  let tower : ∀ n, Sol n := Nat.rec (motive := Sol) ⟨a,u⟩ (fun n s => (next n s).choose)
  obtain ⟨f,r⟩ := F.glue (fun n => (tower n).val) (fun n => (next n (tower n)).choose_spec)
  refine ⟨f,r 0,Transform.ext ?_⟩
  intro x m t
  obtain ⟨n,v,rfl⟩ := F.cover t
  exact (congrArg (p.val x).app (apply_eq (r n) v)).trans (apply_eq (tower n).property v)

theorem enriched (h : ∀ n, Pasting.TrivialFibration ((F.step n).into T)) :
    Pasting.TrivialFibration ((F.inc 0).into T) :=
  fun u => (lift_iff _ _ u).mpr (F.lifts fun n => (lift_iff _ _ u).mp (h n u))

end Exhaustion

end
end SmallObject
end WeakUnits.Theta
