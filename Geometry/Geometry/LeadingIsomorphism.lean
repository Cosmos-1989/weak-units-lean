module
public import Geometry.RightDecalage
public import Geometry.ConservativeRightFibrations

@[expose] public section

/-! # Tracking the leading isomorphism through décalage -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open SSet.HomotopyCategory (homMk)
variable {a b c : X _⦋0⦌}

def edgeOf (a : X _⦋1⦌) : X.Edge (X.δ 1 a) (X.δ 0 a) :=
  Edge.mk a rfl rfl

def IsoEdge (a : X _⦋1⦌) : Prop := IsIso (homMk (edgeOf (X := X) a))

theorem isIso_iff {a b : X _⦋0⦌} (f : X.Edge a b) :
    IsIso (homMk f) ↔ IsoEdge (X := X) f.edge := by
  obtain ⟨f,u,v⟩ := f
  subst a b
  rfl

theorem RightFib.conservative (h : RightFib p) [Y.Quasicategory] {x : X _⦋1⦌}
    (k : IsoEdge (X := Y) (p.app _ x)) : IsoEdge (X := X) x :=
  h.reflects (edgeOf x) ((isIso_iff _).mpr k)

theorem RightFib.first (h : RightFib p) [Y.Quasicategory] (a : Faces X (0 : Fin 2))
    {y : Y _⦋1⦌} (e : ∀ j hj, p.app _ (a j hj) = Y.δ j y) (k : IsoEdge (X := Y) y) :
    ∃ x : X _⦋1⦌, p.app _ x = y ∧ ∀ j hj, X.δ j x = a j hj := by
  let g : Y.Edge (p.app _ (a 1 (by decide))) (Y.δ 0 y) :=
    Edge.mk y (e 1 (by decide)).symm rfl
  obtain ⟨x,l,r⟩ := h.start g ((isIso_iff g).mpr k)
  refine ⟨x,l,?_⟩
  intro i hi
  have b : i = 1 := (show ∀ i : Fin 2, i ≠ 0 → i = 1 by decide) i hi
  subst i
  exact r

def firstTwo (X : SSet.{u}) : ∀ {n : ℕ}, X _⦋n+1⦌ → X _⦋1⦌
  | 0, x => x
  | n+1, x => firstTwo X (n := n) (X.δ (Fin.last _) x)

theorem firstTwo_natural (p : X ⟶ Y) (x : X _⦋n+1⦌) :
    p.app _ (firstTwo X x) = firstTwo Y (p.app _ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstTwo, ih, SSet.δ_naturality_apply]
    rfl

def Leading (a : Faces X (0 : Fin (n+3))) :=
  IsoEdge (X := X) (firstTwo X (baseFace (i := (0 : Fin (n+2))) a))

theorem narrow_leading [X.Quasicategory] {a : Faces X (0 : Fin (n+4))}
    (h : Compatible a) (k : Leading a) :
    Leading (n := n) (narrow (i := (0 : Fin (n+3))) a) := by
  let b := narrow (i := (0 : Fin (n+3))) a
  unfold Leading
  apply RightFib.conservative (p := forget X) (forget_right X)
  rw [firstTwo_natural]
  have e : (forget X).app _ (baseFace (i := (0 : Fin (n+2))) b) =
      X.δ (Fin.last _) (baseFace (i := (0 : Fin (n+3))) a) :=
    narrow_base (i := (0 : Fin (n+3))) h (Fin.last _) (by simp)
  rw [e]
  exact k

end
end WeakUnits.Geometry.Joyal
