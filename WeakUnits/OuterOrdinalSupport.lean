module
public import WeakUnits.OuterOrdinalFaces

@[expose] public section

/-! # Positive support determines the attached face and its parameter -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
namespace Faces
variable {d j : Nat}

variable {u : Delta m n} {v : Delta k n} {s : Delta j m} {t : Delta j k}

theorem contains (a : Face u) (b : Face v) (h : Full s) (e : s.comp u = t.comp v) :
    ∃ f : Delta m k, Face f ∧ f.comp v = u := by
  apply a.factor b
  intro i
  by_cases d : 0 < i.val
  · obtain ⟨l,rfl⟩ := h i d
    exact ⟨t.app l,congrArg (fun w => Delta.app w l) e.symm⟩
  exact ⟨0,Fin.ext ((b.fixed 0 (by simp)).trans
    ((show (0 : Fin (k+1)).val = i.val by simp; omega).trans (a.fixed i (by omega)).symm))⟩

theorem unique {v : Delta m n} {t : Delta j m} (a : Face u) (b : Face v)
    (h : Full s) (e : s.comp u = t.comp v) : u = v ∧ s = t := by
  obtain ⟨f,l,r⟩ := contains a b h e
  have := Rows.rigid l.inj
  subst f
  subst u
  exact ⟨rfl,Delta.ext fun i => b.inj (congrArg (fun w => Delta.app w i) e)⟩

theorem skip {i : Fin (m+2)} (h : 1 < i.val) : Face (Rows.skip i) := by
  constructor
  · intro x y v
    change (Rows.skip i |>.app x).val < (Rows.skip i |>.app y).val
    simp only [Rows.skip]
    split <;> split <;> omega
  intro x t
  exact ite_eq_left (show x.val < i.val by omega)

theorem factor {x : Delta j (m+1)} (i : Fin (m+2)) (h : Miss x i.val) :
    ∃ t : Delta j m, t.comp (Rows.skip i) = x := by
  let t : Delta j m := {
    app := fun j => ⟨if (x.app j).val < i.val then (x.app j).val else (x.app j).val-1,by
      have w := h j
      split <;> omega⟩
    mono := by
      intro a b e
      have v := h a
      have w := h b
      have l := x.mono a b e
      simp only [Fin.mk_le_mk]
      split <;> split <;> omega }
  refine ⟨t,Delta.ext ?_⟩
  intro l
  have w := h l
  apply Fin.ext
  simp only [t,Rows.skip,Delta.comp]
  split
  · rfl
  split <;> omega

theorem miss_of_lt (a : Face u) (v : m < n) (s : Delta k m) : ¬ Full (s.comp u) := by
  intro h
  obtain ⟨_,l,_⟩ := contains (u := Delta.ident n) (v := u)
    ⟨fun _ _ t => t,fun _ _ => rfl⟩ a h rfl
  have := l.bound
  omega

end Faces

end Pin

end MG

end
end WeakUnits.Rezk.Kan
