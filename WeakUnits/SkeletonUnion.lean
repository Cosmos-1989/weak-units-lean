module
public import WeakUnits.SkeletonExtension

@[expose] public section

/-! # Passage to the union of all skeleta without a dimension bound -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
open Theta.Collapse.Wreath

namespace Bundle
variable {D : Bundle X} (f : D.Fills)

noncomputable def stages : (k : Nat) → D.Choice (sk X k)
  | 0 => ⟨fun _ h => (Nat.not_lt_zero _ h.choose_spec.1).elim,
      fun _ _ h => (Nat.not_lt_zero _ h.choose_spec.1).elim⟩
  | k+1 => advance (stages k) f

theorem same (t : X.obj m) (h : k ≤ n) (u : (sk X k).has t) (v : (sk X n).has t) :
    (stages f n).val t v = (stages f k).val t u := by
  induction h with
  | refl => rfl
  | @step n b ih =>
    obtain ⟨i,q,g⟩ := u
    have w : (sk X n).has t := ⟨i,Nat.lt_of_lt_of_le q b,g⟩
    exact ((exists_val (stages f n) f t v).choose_spec.1 w).trans (ih w)

theorem agree (t : X.obj m) (u : (sk X n).has t) :
    (stages f (m+1)).val t (all t) = (stages f n).val t u := by
  rcases Nat.le_total n (m+1) with e|e
  · exact same f t e u _
  exact (same f t e _ u).symm

noncomputable def assemble : D.Choice (full X) where
  val t _ := (stages f _).val t (all t)
  ok := by
    intro m n v a h
    rw [agree f (X.act v a) ((sk X (n+1)).stable v (all a))]
    exact (stages f (n+1)).ok v a (all a)

end Bundle
end Skeleta
end WeakUnits.Pasting
