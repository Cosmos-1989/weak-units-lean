module
public import Geometry.FinalVertex

@[expose] public section

/-! # Horn data for the upper décalage -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

def narrow (a : Faces X i.castSucc) : Faces (decal X) i :=
  fun j hj => a j.castSucc (fun e => hj (Fin.castSucc_injective _ e))

def baseFace (a : Faces X i.castSucc) : X _⦋n+1⦌ :=
  a (Fin.last _) (Fin.castSucc_ne_last i).symm

theorem narrow_base {a : Faces X i.castSucc} (e : Compatible a)
    (j : Fin (n+2)) (hj : j ≠ i) :
    (forget X).app (op ⦋n⦌) (narrow a j hj) = X.δ j (baseFace a) :=
  compatible.mp e j.castSucc (Fin.last _) (fun k => hj (Fin.castSucc_injective _ k))
    (Fin.castSucc_ne_last i).symm (Fin.castSucc_lt_last j)

theorem narrow_ok {a : Faces X i.castSucc} (e : Compatible a) :
    Compatible (narrow a) := by
  cases n with
  | zero => exact trivial
  | succ n =>
    apply compatible.mpr
    intro j k hj hk v
    erw [decal_face, decal_face]
    exact compatible.mp e j.castSucc k.castSucc
      (fun r => hj (Fin.castSucc_injective _ r)) (fun r => hk (Fin.castSucc_injective _ r))
      (Fin.castSucc_lt_castSucc_iff.mpr v)

def broaden (a : Faces (decal X) i) (x : X _⦋n+1⦌) : Faces X i.castSucc :=
  fun j => Fin.lastCases (motive := fun k => k ≠ i.castSucc → X _⦋n+1⦌)
    (fun _ => x) (fun k h => a k (fun e => h (congrArg Fin.castSucc e))) j

theorem broaden_old (a : Faces (decal X) i) (x : X _⦋n+1⦌)
    (j : Fin (n+2)) (hj : j.castSucc ≠ i.castSucc) :
    broaden a x j.castSucc hj = a j (fun r => hj (congrArg Fin.castSucc r)) := by
  unfold broaden
  erw [Fin.lastCases_castSucc]

theorem broaden_last (a : Faces (decal X) i) (x : X _⦋n+1⦌)
    (hj : Fin.last _ ≠ i.castSucc) :
    broaden a x (Fin.last _) hj = x := by
  unfold broaden
  erw [Fin.lastCases_last]

theorem broaden_ok {a : Faces (decal X) i} (e : Compatible a) (x : X _⦋n+1⦌)
    (h : ∀ j hj, (forget X).app (op ⦋n⦌) (a j hj) = X.δ j x) :
    Compatible (broaden a x) := by
  apply compatible.mpr
  intro j k hj hk v
  cases j using Fin.lastCases
  · exact (not_lt_of_ge (Fin.le_last k) v).elim
  rename_i j
  cases k using Fin.lastCases
  · rw [broaden_old,broaden_last]
    exact h j (fun r => hj (congrArg Fin.castSucc r))
  rename_i k
  rw [broaden_old,broaden_old]
  have u := Fin.castSucc_lt_castSucc_iff.mp v
  have l : j ≠ i := fun r => hj (congrArg Fin.castSucc r)
  have r : k ≠ i := fun s => hk (congrArg Fin.castSucc s)
  cases n with
  | zero => omega
  | succ n =>
    have b := compatible.mp e j k l r u
    erw [decal_face,decal_face] at b
    exact b

end
end WeakUnits.Geometry.Joyal
