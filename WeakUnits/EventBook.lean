module
public import WeakUnits.ScriptCuts

@[expose] public section

/-! # Choosing a representative for each arrow, and separating its events by cuts -/
namespace WeakUnits.Cutting
open Words Orders Join
variable {G C : Type} {M : Model G C}

structure Book (M : Model G C) where
  top : Top M
  ends : Ends top
  E : C → Type
  eq : ∀ a, DecidableEq (E a)
  D : ∀ a, Events M a (E a)

namespace Book
variable (K : Book M) {a x y : C}

instance (a) : DecidableEq (K.E a) := K.eq a
abbrev R (a) := (K.D a).rel

structure Pair (a : C) where
  left : C
  right : C
  seq : K.top.seq left right a

variable {K}

namespace Pair
variable {v w : K.Pair a}

theorem ext (h : v.left = w.left) (k : v.right = w.right) : v = w := by
  cases v; cases w; congr

noncomputable def mark (v : K.Pair a) := (splitting K.top (K.D a) v.seq).choose

theorem split (v : K.Pair a) : Split K.top (K.D a) v.left v.right v.mark :=
  (splitting K.top (K.D a) v.seq).choose_spec

theorem ideal (v : K.Pair a) : Ideal (K.R a) v.mark := v.split.ideal _ _

theorem inj (h : v.mark = w.mark) : v = w := by
  have r := v.split
  rw [h] at r
  have t := r.recover _ _ K.ends w.split
  exact ext t.1 t.2

end Pair
variable (K)

theorem realizes {p} (h : Ideal (K.R a) p) : ∃ v : K.Pair a, v.mark = p := by
  obtain ⟨x,y,t⟩ := Split.of_ideal K.top (K.D a) h
  let v : K.Pair a := ⟨x,y,t.1⟩
  exact ⟨v,v.split.unique _ _ t⟩

theorem empty (a) : ∃ v : K.Pair a, ∀ i, v.mark i = false := by
  obtain ⟨v,t⟩ := K.realizes (a := a) (p := zero) (fun _ _ _ => id)
  exact ⟨v,congrFun t⟩

theorem full (a) : ∃ v : K.Pair a, ∀ i, v.mark i = true := by
  obtain ⟨v,t⟩ := K.realizes (a := a) (p := fun _ => true) (fun _ _ _ => id)
  exact ⟨v,congrFun t⟩

theorem below (j : K.E a) : ∃ v : K.Pair a, ∀ i, v.mark i = true ↔ K.R a i j ∨ i = j := by
  classical
  let p : K.E a → Bool := fun i => decide (K.R a i j ∨ i = j)
  have h : Ideal (K.R a) p := by
    intro x y r t
    apply decide_eq_true
    rcases of_decide_eq_true t with k|rfl
    · exact .inl ((K.D a).trans _ _ _ r k)
    exact .inl r
  obtain ⟨v,l⟩ := K.realizes h
  exact ⟨v,fun i => by simp [l,p]⟩

theorem detect {i j : K.E a} (h : ∀ v : K.Pair a, v.mark i = v.mark j) : i = j := by
  obtain ⟨u,r⟩ := K.below i
  obtain ⟨v,s⟩ := K.below j
  have f := (r j).mp ((h u).symm.trans ((r i).mpr (.inr rfl)))
  have g := (s i).mp ((h v).trans ((s j).mpr (.inr rfl)))
  exact g.resolve_left (fun e => (K.D a).irr i ((K.D a).trans i j i e
    (f.resolve_right (fun w => (K.D a).irr i (w ▸ e)))))

theorem no_events (h : K.top.count a = 0) (i : K.E a) : False :=
  List.not_mem_nil ((List.length_eq_zero_iff.mp ((size K.top (K.D a)).trans h)) ▸ (K.D a).all i)

theorem listed (a) : Listed (K.E a) := ⟨_,(K.D a).all⟩

end Book
end WeakUnits.Cutting

namespace WeakUnits.Rewriting
open Cutting Marked
variable {P : Rules}

noncomputable def planeBook (P : Rules) : Book (model2 P) where
  top := top2 P
  ends := ends₂ P
  E a := (Board.exists_state a).choose.Event
  eq _ := Classical.typeDecidableEq _
  D a := by
    let A := (Board.exists_state a).choose
    exact Eq.mp (congrArg (fun x => Words.Events (model2 P) x A.Event)
      (Board.exists_state a).choose_spec) A.events

noncomputable def spaceBook (Z : Three P) : Book (model3 Z) where
  top := top3 Z
  ends := ends₃ Z
  E a := Fin (exists_script a).choose
  eq _ := inferInstance
  D a := (exists_script a).choose_spec.choose_spec.events

end WeakUnits.Rewriting
