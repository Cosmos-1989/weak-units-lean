module
public import WeakUnits.FirstVertex

@[expose] public section

/-! # Extending a contraction prescribed on the latching part in one degree -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

namespace Constant
open Skeleta (sk Onto)
open Track (line mono frame along cylinder)
open Cylinder (const)
noncomputable section

structure Motion (X : Pre delta) (k : Nat) where
  run : ∀ m, PartialMap (line (low X m k)) (X.obj m)
  base : ∀ {m n} (x : (X.obj m).obj n) (h : (low X m k).has x) (t : Arrow n 1),
    (initial X m).app ((run m).val (x,t) h) = (initial X m).app x
  start : ∀ {m n} (x : (X.obj m).obj n) (h : (low X m k).has x),
    (run m).val (x,const 0 n) h = (project X m).app x
  finish : ∀ {m n} (x : (X.obj m).obj n) (h : (low X m k).has x), (run m).val (x,const 1 n) h = x
  deg : ∀ {a m n} (u : Arrow a m), Onto u → ∀ (x : (X.obj m).obj n)
    (h : (low X m k).has x) (t : Arrow n 1),
    (run a).val ((X.act u).app x,t) (stable u h) = (X.act u).app ((run m).val (x,t) h)

def vacant (X : Pre delta) : Motion X 0 where
  run _ := ⟨fun _ h => (Nat.not_lt_zero _ h.choose_spec.1).elim,
    fun _ _ ⟨_,l,_⟩ => (Nat.not_lt_zero _ l).elim⟩
  base _ := fun ⟨_,l,_⟩ => (Nat.not_lt_zero _ l).elim
  start _ := fun ⟨_,l,_⟩ => (Nat.not_lt_zero _ l).elim
  finish _ := fun ⟨_,l,_⟩ => (Nat.not_lt_zero _ l).elim
  deg _ _ _ := fun ⟨_,l,_⟩ => (Nat.not_lt_zero _ l).elim

structure One (H : Motion X k) where
  hom : Homotopy (project X k) (identity _)
  base : ∀ {n} (x : (X.obj k).obj n) (t : Arrow n 1),
    (initial X k).app (hom.run x t) = (initial X k).app x
  old : ∀ {n} (x : (X.obj k).obj n) (h : (low X k k).has x) (t : Arrow n 1),
    hom.run x t = (H.run k).val (x,t) h

theorem one (h : TrivialFibration (initial X k)) (H : Motion X k) : Nonempty (One H) := by
  let i : Pasting.Below (low X k k) (Pasting.full _) := fun _ _ => trivial
  obtain ⟨t,m,l,r,q⟩ := Track.by_perimeter i (h _) (H.run k) (project X k).partial
    (identity _).partial (cylinder (initial X k).partial)
    (PartialMap.ext H.start) (PartialMap.ext H.finish)
    (PartialMap.ext fun x u => H.base x.1 u x.2) (PartialMap.ext fun x _ => over x) rfl
  exact ⟨⟨⟨fun x u => t.val (x,u) trivial,fun f x u => t.natural f (x,u) trivial,
    fun x => val_eq l x trivial,fun x => val_eq r x trivial⟩,
    fun x u => val_eq q (x,u) trivial,fun x g u => val_eq m (x,u) g⟩⟩

end
end Constant

end Bisimplex
end WeakUnits.Theta
