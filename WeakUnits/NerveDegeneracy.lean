module
public import WeakUnits.WreathNerve
public import WeakUnits.ThetaCollapseCells

@[expose] public section

/-! # Constant edges and stabilizers of labels -/
namespace WeakUnits.Theta.Collapse
variable {S : Cat} {D : Support S} {X : Site.SetPre S} {x : S.Obj}

theorem detected (H : Collapse S D) {a : X.obj x}
    (e : ∀ f : S.hom x x, X.res f a = a → f = S.unit x) : Nondegenerate D X a := by
  intro y p hp b r
  obtain ⟨s,hs⟩ := hp
  apply H.lower (f := s)
  refine ⟨p,e _ ?_⟩
  rw [← r,← X.comp,X.comp s p,hs,X.ident]

end WeakUnits.Theta.Collapse

namespace WeakUnits.Interval
open Theta Pasting Theta.Collapse.Wreath
variable {n : Nat} {C : Type} {A : Category C}

/-- Repeat the left endpoint of an edge. -/
def merge (i : Fin n) : Arrow n n where
  atV j _ := if j = i.val+1 then i.val else j
  bound _ _ := by split <;> omega
  mono _ _ _ _ _ := by split <;> split <;> omega

theorem merge_diff (i : Fin n) : merge i ≠ Arrow.ident n := by
  intro e
  have h := congrArg (fun t => Arrow.atV t (i.val+1) i.isLt) e
  simp [merge,Arrow.ident] at h

theorem Chain.repeat (p : Chain A n) {i : Fin n} (h : A.Idle (p.edge i)) :
    p.res (merge i) = p := by
  have backward (j hj) : (merge i).atV j hj ≤ j := by simp only [merge]; split <;> omega
  have zero (j hj) : A.Idle (p.part _ j (backward j hj) hj) := by
    by_cases e : j = i.val+1
    · subst j
      rw [p.congr (show (merge i).atV (i.val+1) hj = i.val by simp [merge]) rfl
        (c := Nat.le_succ _) (d := i.isLt)]
      exact h
    rw [p.congr (show (merge i).atV j hj = j by simp [merge,e]) rfl
      (c := Nat.le_refl _) (d := hj)]
    exact p.idle _ _
  apply ext
  intro j k a b
  have l := backward j (Nat.le_trans a b)
  have r := backward k b
  exact ((p.join _ _ _ ((merge i).mono j k _ _ a) r b).right (zero k b)).trans
    ((p.join _ _ _ l a b).left (zero j _)).symm

theorem Chain.constant {m : Nat} (p : Chain A n) {f : Arrow m n} {i : Fin m}
    (h : Joint f i) : A.Idle ((p.res f).edge i) := by
  unfold Joint at h
  unfold edge res
  dsimp only
  rw [p.congr h rfl (c := Nat.le_refl _) (d := f.bound _ i.isLt)]
  exact p.idle _ _

end WeakUnits.Interval
