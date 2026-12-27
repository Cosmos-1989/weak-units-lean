module
public import Geometry.RightBaseChange

@[expose] public section

/-! # Forgetting the last vertex is a right fibration, also relative to inner fibrations -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

abbrev Shift (p : X ⟶ Y) := changeBase p (forget Y)

def relative (p : X ⟶ Y) : decal X ⟶ Shift p where
  app a := ↾fun x => ⟨((forget X).app _ x, p.app _ x),
    ConcreteCategory.congr_hom (p.naturality (Last.base.app a.unop).op) x⟩
  naturality a b v := by
    apply ConcreteCategory.hom_ext
    intro x
    have e := ConcreteCategory.congr_hom ((forget X).naturality v) x
    have t := ConcreteCategory.congr_hom (p.naturality (Last.add.map v.unop).op) x
    exact Subtype.ext (Prod.ext e t)

theorem fill_faces [X.Quasicategory] (a : Faces X i) (h : Compatible a)
    (l : 0 < i) (r : i < Fin.last (n+1)) :
    ∃ z : X _⦋n+1⦌, ∀ j hj, X.δ j z = a j hj := by
  obtain ⟨f,w⟩ := write h
  obtain ⟨g,t⟩ := Quasicategory.hornFilling l r f
  exact ⟨yonedaEquiv g, w ▸ (faces_eq f g).mp t.symm⟩

theorem forget_right (X : SSet.{u}) [X.Quasicategory] : RightFib (forget X) := by
  intro n i l a e x t
  obtain ⟨z,h⟩ := fill_faces (broaden a x) (broaden_ok e x t)
    (show 0 < i.castSucc from Fin.castSucc_lt_castSucc_iff.mpr l)
    (Fin.castSucc_lt_last i)
  refine ⟨z,(h (Fin.last _) (Fin.castSucc_ne_last i).symm).trans (broaden_last ..),?_⟩
  intro j hj
  have v : j.castSucc ≠ i.castSucc := fun b => hj (Fin.castSucc_injective _ b)
  exact (decal_face j z).trans ((h _ v).trans (broaden_old ..))

theorem relative_right (p : X ⟶ Y) [InnerFibration p] : RightFib (relative p) := by
  intro n i l a e y t
  let x : X _⦋n+1⦌ := y.val.1
  let z : Y _⦋n+2⦌ := y.val.2
  have b : ∀ j hj, (forget X).app (op ⦋n⦌) (a j hj) = X.δ j x :=
    fun j hj => congrArg (fun w => (left p (forget Y)).app (op ⦋n⦌) w) (t j hj)
  have q : ∀ j hj, p.app _ (broaden a x j hj) = Y.δ j z := by
    intro j hj
    cases j using Fin.lastCases
    · rw [broaden_last]
      exact y.property
    rename_i j
    rw [broaden_old]
    exact (congrArg (fun w => (right p (forget Y)).app (op ⦋n⦌) w)
      (t j (fun r => hj (congrArg Fin.castSucc r)))).trans (decal_face j z)
  obtain ⟨r,u,v⟩ := inner_lifts (p := p)
    (show 0 < i.castSucc from Fin.castSucc_lt_castSucc_iff.mpr l) (Fin.castSucc_lt_last i)
    (broaden a x) (broaden_ok e x b) z q
  refine ⟨r,Subtype.ext (Prod.ext ?_ u),?_⟩
  · exact (v (Fin.last _) (Fin.castSucc_ne_last i).symm).trans (broaden_last ..)
  intro j hj
  have w : j.castSucc ≠ i.castSucc := fun s => hj (Fin.castSucc_injective _ s)
  exact (decal_face j r).trans ((v _ w).trans (broaden_old ..))

end
end WeakUnits.Geometry.Joyal
