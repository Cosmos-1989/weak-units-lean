module
public import WeakUnits.CopiedSlots

@[expose] public section

/-! # Retaining all columns outside the inserted seam -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
namespace Band
variable {J : Cat} {W : Wide J} {N : System A.next W}
    {X Y : Shape J} {x : J.Obj} {a : B} {l m u : Nat}


open Insertion
variable {i : Fin X.len} {s : At N X} {t : At N (twice X i)} {h : d < 4}

theorem single_read (h : d < 4) (s : At N X) {x : J.Obj}
    (p : l < u) (w : u ≤ X.len) (e : Native.String.Pick W X x l u)
    (k : Fin X.len) (a : l = k.val) (b : u = k.val+1) :
    (⟨_,s.val.read h l u p w e⟩ : Piece (N.atShape x)) =
      ⟨_,s.val.entry k (e k (Nat.le_of_eq a) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) b.symm))⟩ := by
  subst l u
  exact congrArg (Piece.mk _ (A := N.atShape x)) (s.val.singleton h w e)

theorem skip_other {i j : Fin m} (e : i ≠ j) :
    (skipAt i).atV (j.val+1) j.isLt =
      (skipAt i).atV j.val (Nat.le_of_lt j.isLt) + 1 := by
  have ne : i.val ≠ j.val := fun a => e (Fin.ext a)
  rw [skip_value,skip_value]
  split <;> split <;> omega

theorem unchanged (h : d < 4) (t : At N (twice X i))
    {j : Fin X.len} (e : i ≠ j) {k : Fin (X.len+1)} (c : Cross (skipAt i) j k) :
    row (merge h i t) j = part t j k c := by
  have a : (skipAt i).atV j.val (Nat.le_of_lt j.isLt) = k.val :=
    Nat.le_antisymm c.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq c.2 (skip_other e)))
  have b := (skip_other e).trans (congrArg Nat.succ a)
  let p := positive (W := W) (X := X) i
  exact single_read h t (p.1.step j) ((diagonal i).outer.bound _ j.isLt)
    (Native.String.picked _ p j) k a b

theorem full_copy {k : Fin (X.len+1)} (p : Cross (skipAt i) i k) :
    k = front i ∨ k = back i := by
  have l := p.1
  have r := p.2
  rw [skip_value,ite_eq_left (Nat.le_refl _)] at l
  rw [skip_value,ite_eq_right (Nat.not_succ_le_self _)] at r
  have e : k.val = i.val ∨ k.val = i.val+1 := by omega
  exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)

theorem same_split {t v : At N (twice X i)}
    (q : merge h i t = merge h i v) (x : before t = before v) (y : after t = after v) : t = v := by
  have e (j : Fin X.len) (k : Fin (X.len+1)) (r : Cross (skipAt i) j k) :
      part t j k r = part v j k r := by
    by_cases p : i = j
    · subst j
      rcases full_copy r with rfl|rfl
      · exact x
      exact y
    exact (unchanged h t p r).symm.trans ((congrArg (fun s => row s j) q).trans
      (unchanged h v p r))
  exact ext (Nat.zero_lt_succ _) (fun k => (same_part t k).symm.trans
    ((e _ k (copied i k)).trans (same_part v k)))

end Band

end
end WeakUnits.Cells.Plane
