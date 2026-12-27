module
public import Geometry.LeadingIsomorphism

@[expose] public section

/-! # Joyal's special outer horn lifting theorem via iterated décalage -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

/-- A relative face problem in one lower dimension. -/
theorem descend_lift {a : Faces X i.castSucc} (h : Compatible a)
    {y : Y _⦋n+2⦌} (e : ∀ j hj, p.app _ (a j hj) = Y.δ j y) :
    ∃ z : (Shift p) _⦋n+1⦌, (left p (forget Y)).app _ z = baseFace a ∧
      (∀ j hj, (relative p).app _ (narrow a j hj) = (Shift p).δ j z) ∧
      (∀ t : (decal X) _⦋n+1⦌, (relative p).app _ t = z →
        (∀ j hj, (decal X).δ j t = narrow a j hj) →
          p.app (op ⦋n+2⦌) t = y ∧ ∀ j hj, X.δ j t = a j hj) := by
  let z : (Shift p) _⦋n+1⦌ :=
    ⟨(baseFace a,y),e (Fin.last _) (Fin.castSucc_ne_last i).symm⟩
  refine ⟨z,rfl,?_,?_⟩
  · intro j hj
    exact Subtype.ext (Prod.ext (narrow_base h j hj)
      ((e j.castSucc (fun r => hj (Fin.castSucc_injective _ r))).trans
        (decal_face j y).symm))
  intro t l r
  refine ⟨congrArg (fun v => (right p (forget Y)).app (op ⦋n+1⦌) v) l,?_⟩
  intro j hj
  cases j using Fin.lastCases
  · exact congrArg (fun v => (left p (forget Y)).app (op ⦋n+1⦌) v) l
  rename_i j
  exact (decal_face j t).symm.trans (r j (fun v => hj (congrArg Fin.castSucc v)))

/-- If the first edge is an isomorphism, the first outer horn lifts through
any inner fibration between quasicategories. -/
theorem special [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    (a : Faces X (0 : Fin (n+3))) (h : Compatible a) (k : Leading a)
    (y : Y _⦋n+2⦌) (e : ∀ j hj, p.app _ (a j hj) = Y.δ j y) :
    ∃ x : X _⦋n+2⦌, p.app _ x = y ∧ ∀ j hj, X.δ j x = a j hj := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨z,r,t,u⟩ := descend_lift (i := (0 : Fin 2)) (p := p) h e
    have l : RightFib (left p (forget Y)) := RightFib.change (forget_right Y) p
    let _ : InnerFibration (left p (forget Y)) := RightFib.inner l
    let _ : Quasicategory (Shift p) := quasicategory_of_innerFibration (left p (forget Y))
    have c : IsoEdge (X := Shift p) z :=
      RightFib.conservative l (by rw [r]; exact k)
    obtain ⟨x,b,s⟩ := RightFib.first (relative_right p) _ t c
    exact ⟨x,u x b s⟩
  | succ n ih =>
    obtain ⟨z,_,t,u⟩ := descend_lift (i := (0 : Fin (n+3))) (p := p) h e
    let _ : InnerFibration (left p (forget Y)) :=
      RightFib.inner (RightFib.change (forget_right Y) p)
    let _ : Quasicategory (Shift p) := quasicategory_of_innerFibration (left p (forget Y))
    let _ : InnerFibration (forget X) := RightFib.inner (forget_right X)
    let _ : Quasicategory (decal X) := quasicategory_of_innerFibration (forget X)
    let _ : InnerFibration (relative p) := RightFib.inner (relative_right p)
    obtain ⟨x,b,s⟩ := ih (p := relative p) _ (narrow_ok (i := (0 : Fin (n+3))) h)
      (narrow_leading h k) z t
    exact ⟨x,u x b s⟩

end
end WeakUnits.Geometry.Joyal
