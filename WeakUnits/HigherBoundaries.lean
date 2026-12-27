module
public import WeakUnits.BoundaryLifting

@[expose] public section

/-! # Lifting above a given skeleton -/

namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
variable {p : Map X Y}

/-- All boundary inclusions in dimensions at least `r`. -/
def Higher (r : Nat) (p : Map X Y) : Prop :=
  ∀ n, r ≤ n → Lifts p (attachBoundary n)

/-- The relative inclusion contains all the simplices of dimension less than `r`. -/
def Through (r : Nat) (_i : Below U V) : Prop :=
  ∀ {n}, n < r → ∀ t : K.obj n, V.has t → U.has t

theorem on_boundary (r n : Nat) (e : r ≤ n) : Through r (attachBoundary n) := by
  rintro m h a _ ⟨u,w⟩
  have l := Theta.Collapse.Wreath.left_le w n (Nat.le_refl n)
  exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le h e) (Nat.le_trans l (u.bound _ _))

variable {r : Nat} {i : Below U V}

theorem Higher.solves (k : Higher r p) (j : Through r i)
    (a : PartialMap U X) (b : PartialMap V Y) (e : a.post p = b.restr i) :
    Solvable (equation p a b) := by
  intro n t q h
  by_cases d : U.has t.val
  · let u : U.toSimp.obj n := ⟨t.val,d⟩
    exact ⟨over a u,PartialMap.ext fun v g => ((h v g).2 _).symm,fun v =>
      ⟨val_eq e _ _,fun _ => rfl⟩⟩
  have z : r ≤ n := Nat.le_of_not_gt fun l => d (j l _ t.property)
  obtain ⟨v,w,f⟩ := k n z q (over b t) (PartialMap.ext fun u v => (h u v).1)
  refine ⟨v,w,fun u => ⟨val_eq f u trivial,?_⟩⟩
  intro g
  have y : (boundary n).has u := by
    rintro ⟨s,l⟩
    apply d
    have c : K.act s (K.act u t.val) = t.val :=
      (K.comp s _ _).trans ((congrArg (fun w => K.act w t.val) l).trans (K.ident _))
    exact c ▸ U.stable s g
  exact (val_eq w u y).trans ((h u y).2 g)

theorem Higher.lifts (k : Higher r p) (j : Through r i) : Lifts p i := by
  intro a b e
  obtain ⟨d,h⟩ := sections (k.solves j a b e)
  exact ⟨⟨fun t w => d.app ⟨t,w⟩,fun u t w => d.natural u ⟨t,w⟩⟩,
    PartialMap.ext fun t w => (h ⟨t,i t w⟩).2 w,PartialMap.ext fun t w => (h ⟨t,w⟩).1⟩

theorem higher_iff (r : Nat) : Higher r p ↔
    ∀ {K : Simp} {U V : Sub K} (i : Below U V), Through r i → Lifts p i :=
  ⟨fun h {_ _ _} _ j => h.lifts j,fun t n e => t _ (on_boundary _ n e)⟩

end Skeleta
end WeakUnits.Pasting
