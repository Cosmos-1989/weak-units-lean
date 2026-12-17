module
public import WeakUnits.ProductNames

@[expose] public section

/-! # Flattening commutes with both lower products -/
namespace WeakUnits.Rewriting
open Marked Cube
variable {P : Rules} {Z : Three P} {I J : Type} {d : Axis}
    {C : Cube Z I} {T : Cube Z J}

namespace Cube
variable [DecidableEq I] [DecidableEq J]

theorem put_other_left (s : I ⊕ J → Bool) (i : I) :
    put s (Sum.inl i) ∘ Sum.inr = s ∘ Sum.inr := by
  funext j; simp [put,set]

theorem put_other_right (s : I ⊕ J → Bool) (j : J) :
    put s (Sum.inr j) ∘ Sum.inl = s ∘ Sum.inl := by
  funext i; simp [put,set]

theorem Linked.left_steps (h : C.Linked T d) (s : I ⊕ J → Bool) (p : List I) :
    plain ((C.join T h).script s (p.map Sum.inl)) =
      d.L.carry (T.vertex (s ∘ Sum.inr)) (plain (C.script (s ∘ Sum.inl) p)) := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih =>
    rw [List.map_cons,script,script,plain_cons,plain_cons,ih,h.left_edge,put_other_left,
      put_comp s inl_inj]
    rfl

theorem Linked.right_steps (h : C.Linked T d) (s : I ⊕ J → Bool) (q : List J) :
    plain ((C.join T h).script s (q.map Sum.inr)) =
      d.R.carry (C.vertex (s ∘ Sum.inl)) (plain (T.script (s ∘ Sum.inr) q)) := by
  induction q generalizing s with
  | nil => rfl
  | cons j q ih =>
    rw [List.map_cons,script,script,plain_cons,plain_cons,ih,h.right_edge,put_other_right,
      put_comp s inr_inj]
    rfl

theorem left_complete (p : List I) (all : ∀ i, i ∈ p) :
    done (zero (I := I ⊕ J)) (p.map Sum.inl) ∘ Sum.inl = one := by
  funext i
  exact (done_zero _ _).mpr (List.mem_map.mpr ⟨i,all _,rfl⟩)

theorem right_empty (p : List I) : done (zero (I := I ⊕ J)) (p.map Sum.inl) ∘ Sum.inr = zero := by
  funext j
  exact Bool.eq_false_iff.mpr (fun h => by
    obtain ⟨_,_,e⟩ := List.mem_map.mp ((done_zero _ _).mp h)
    contradiction)

theorem Linked.eval_join (h : C.Linked T d) :
    (C.join T h).eval = d.lower C.eval T.eval := by
  rw [C.eval_path C.enumerates,T.eval_path T.enumerates,Axis.lower_mk _ _ _ (h.vtx zero zero),eval_path _ (C.enumerates.sum T.enumerates)]
  apply Cell3.eq.mpr
  refine ⟨h.vertex_join _,?_⟩
  change Exchange3 (plain ((C.join T h).script zero (sumList C.listing T.listing)))
    (d.steps (T.vertex zero) (C.vertex one)
      (plain (C.script zero C.listing)) (plain (T.script zero T.listing)))
  rw [sumList,script_append,plain_append,h.left_steps,h.right_steps,left_complete _ C.enumerates.2,
    right_empty]
  exact .refl _

end Cube

open Axis

theorem flatten_prod {a b : Cell3 Z} (e : d.Fits a.src b.src)
    (h : a.Discrete) (k : b.Discrete) :
    flatten ⟨d.lower a b,(discrete_product e).mpr ⟨h,k⟩⟩ =
      d.prod (flatten ⟨a,h⟩) (flatten ⟨b,k⟩) := by
  obtain ⟨_,C,rfl⟩ := a.exists_cube h
  obtain ⟨_,T,rfl⟩ := b.exists_cube k
  have m := linked_of_vtx (C := C) (T := T) (d := d) (s := zero) (t := zero) e
  have f : (⟨d.lower C.eval T.eval,(discrete_product e).mpr ⟨h,k⟩⟩ : DiscreteArrow Z) =
      ⟨(C.join T m).eval,(C.join T m).discrete⟩ := Subtype.ext m.eval_join.symm
  rw [f,flatten_eval,flatten_eval,flatten_eval,m.flat_join]

theorem raise_prod {x y : Cell Z.enlarged} (h : d.Fits x y) :
    (raiseArrow (d.prod x y)).val = d.lower (raiseArrow x).val (raiseArrow y).val := by
  obtain ⟨_,C,rfl⟩ := Cube.generate x
  obtain ⟨_,T,rfl⟩ := Cube.generate y
  have m : C.Linked T d := h
  rw [← m.flat_join,raise_flat,raise_flat,raise_flat,m.eval_join]

end WeakUnits.Rewriting
