module
public import WeakUnits.IndexedLocalization
public import WeakUnits.GlobalLabelledFamilies
public import WeakUnits.RowFactorization

@[expose] public section

/-! # The diagonal and the objectwise replacement retain all bisimplicial maps -/
namespace WeakUnits.Theta.Bisimplex
open Pasting
open Ordinary (Relative RelFun)
noncomputable section
variable {m n k : Nat}

theorem retract_ordinal (h : m ≤ n) :
    ∃ a : Arrow m n, ∃ b : Arrow n m, a.comp b = Arrow.ident m :=
  ⟨⟨fun i _ => i,fun _ e => Nat.le_trans e h,fun _ _ _ _ e => e⟩,
    ⟨fun i _ => min i m,fun _ _ => Nat.min_le_right _ _,fun _ _ _ _ _ => by omega⟩,Arrow.ext fun i p => Nat.min_eq_left p⟩

theorem diagonal_faithful {X Y : Pre delta} : Function.Injective (diagMap (X := X) (Y := Y)) := by
  intro f g e
  refine Transform.ext fun m n x => ?_
  obtain ⟨a,b,u⟩ := retract_ordinal (Nat.le_max_left m n)
  obtain ⟨c,d,v⟩ := retract_ordinal (Nat.le_max_right m n)
  let y := read X b d x
  have h : (f.val (max m n)).app y = (g.val (max m n)).app y :=
    congrArg (fun p : Map (diag X) (diag Y) => p.app y) e
  have l : read X a c y = x := by rw [show y = read X b d x from rfl,read_comp,u,v,read_id]
  exact (congrArg (f.val m).app l.symm).trans
    ((read_map f a c y).trans ((congrArg (read Y a c) h).trans
      ((read_map g a c y).symm.trans (congrArg (g.val m).app l))))

open Positive.Row (fibrantMap replace replace_mono replace_natural)

theorem replace_faithful {C : Cat} {X Y : Pre C} {f g : Transform X Y}
    (h : fibrantMap f = fibrantMap g) : f = g := by
  have e := (replace_natural f).symm.trans
    ((congrArg (replace X).thenMap h).trans (replace_natural g))
  exact Transform.ext fun x k t => replace_mono Y x k (SmallObject.apply_eq e t)

end
end WeakUnits.Theta.Bisimplex
