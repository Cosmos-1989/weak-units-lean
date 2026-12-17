module
public import WeakUnits.FlatReindex

@[expose] public section

/-!
# Flattening discrete three-arrows

The two quotient constructions have the same fibres on simultaneous
contexts. This gives mutually inverse maps even in the presence of
repeated labels, and in the absence of any marked symbols.
-/
namespace WeakUnits.Rewriting
open Marked
variable {P : Rules} {Z : Three P} {I J : Type}

theorem Enumerates.map {p : List J} (a : Enumerates p) {g : J → I}
    (inj : Function.Injective g) (surj : Function.Surjective g) : Enumerates (p.map g) := by
  constructor
  · apply List.pairwise_map.mpr
    exact a.1.imp (fun n e => n (inj e))
  intro i
  obtain ⟨j,rfl⟩ := surj i
  exact List.mem_map.mpr ⟨_,a.2 j,rfl⟩

namespace Cube
variable [DecidableEq I] [DecidableEq J] {g : J → I} {C : Cube Z I} {T : Cube Z J}

theorem put_comp (s : I → Bool) (inj : Function.Injective g) (j : J) :
    put (s ∘ g) j = put s (g j) ∘ g := by
  funext k
  simp [put,set,inj.eq_iff]

theorem face_script (C : Cube Z I) (inj : Function.Injective g)
    (surj : Function.Surjective g) (s : I → Bool) (q : List J) :
    plain ((C.face zero g inj).script (s ∘ g) q) = plain (C.script s (q.map g)) := by
  induction q generalizing s with
  | nil => rfl
  | cons j q ih =>
    have k : C.face zero g inj = C.face s g inj := C.face_congr g inj fun i h => by
      obtain ⟨k,rfl⟩ := surj i
      exact False.elim (h k rfl)
    have e : (C.face zero g inj).edge (s ∘ g) j = C.edge s (g j) := by
      rw [k,C.edge_face]
    simp only [List.map_cons,script,plain_cons,e,put_comp s inj,ih]

theorem face_eval (C : Cube Z I) (inj : Function.Injective g)
    (surj : Function.Surjective g) : (C.face zero g inj).eval = C.eval := by
  let T := C.face zero g inj
  rw [C.eval_path (T.enumerates.map inj surj)]
  apply Cell3.eq.mpr
  refine ⟨C.vertex_face zero g inj,?_⟩
  change Exchange3 (plain (T.script zero T.listing)) (plain (C.script zero (T.listing.map g)))
  rw [show plain (T.script zero T.listing) = _ from C.face_script inj surj zero T.listing]
  exact .refl _

theorem eval_of_flat (e : C.flat = T.flat) : C.eval = T.eval := by
  obtain ⟨g,inj,surj,rfl⟩ := corresponds e
  exact (C.face_eval inj surj).symm

theorem reindex_of_eval (e : C.eval = T.eval) :
    ∃ (g : J → I) (inj : Function.Injective g), Function.Surjective g ∧ C.face zero g inj = T := by
  have b : T.vertex zero = C.vertex zero := congrArg Cell3.src e.symm
  have h : Exchange3 (plain (T.script zero T.listing)) (plain (C.script zero C.listing)) :=
    (Cell3.eq.mp e.symm).2
  obtain ⟨r,a,m⟩ := lift_exchange (s := T.script zero T.listing) h rfl
  have n : Enumerates (labels r) :=
    (show Enumerates (labels (T.script zero T.listing)) by
      rw [labels_script]; exact T.enumerates).transfer a.perm
  have l : C.listing.length = (labels r).length := by
    have eq := congrArg List.length m
    have u := congrArg List.length (C.labels_script zero C.listing)
    simp only [plain,labels,List.length_map] at eq u
    simp only [labels,List.length_map,eq,u]
  obtain ⟨g,f,k,_,fg,gf⟩ := C.enumerates.matching n l
  have inj := injection_of_inverse fg
  have surj : Function.Surjective g := fun i => ⟨f i,gf i⟩
  let D := C.face zero g inj
  have u : D.script zero (labels r) = r := by
    apply eq_of_parts (D.labels_script _ _)
    exact (C.face_script inj surj zero (labels r)).trans (by rw [k,m])
  refine ⟨g,inj,surj,D.by_script ((C.vertex_face zero g inj).trans b.symm) n T.enumerates ?_⟩
  rw [u]; exact a.symm

theorem flat_of_eval (e : C.eval = T.eval) : C.flat = T.flat := by
  obtain ⟨g,inj,surj,rfl⟩ := reindex_of_eval e
  exact (C.face_flat zero inj surj).symm

theorem eval_eq_flat : C.eval = T.eval ↔ C.flat = T.flat := ⟨flat_of_eval,eval_of_flat⟩

end Cube

abbrev DiscreteArrow (Z : Three P) := {a : Cell3 Z // a.Discrete}

noncomputable def flatten (a : DiscreteArrow Z) : Cell Z.enlarged :=
  (a.val.exists_cube a.property).choose_spec.choose.flat

noncomputable def raiseArrow (x : Cell Z.enlarged) : DiscreteArrow Z :=
  let C := (Cube.generate x).choose_spec.choose
  ⟨C.eval,C.discrete⟩

theorem flatten_eval [DecidableEq I] (C : Cube Z I) (h : C.eval.Discrete) :
    flatten ⟨C.eval,h⟩ = C.flat :=
  Cube.flat_of_eval (C.eval.exists_cube h).choose_spec.choose_spec

theorem raise_flat [DecidableEq I] (C : Cube Z I) : (raiseArrow C.flat).val = C.eval :=
  Cube.eval_of_flat (Cube.generate C.flat).choose_spec.choose_spec

theorem raise_flatten (a : DiscreteArrow Z) : raiseArrow (flatten a) = a :=
  Subtype.ext ((raise_flat _).trans (a.val.exists_cube a.property).choose_spec.choose_spec)

theorem flatten_raise (x : Cell Z.enlarged) : flatten (raiseArrow x) = x :=
  (flatten_eval _ _).trans (Cube.generate x).choose_spec.choose_spec

theorem discrete_correspondence (Z : Three P) :
    (∀ a : DiscreteArrow Z, raiseArrow (flatten a) = a) ∧
    (∀ x : Cell Z.enlarged, flatten (raiseArrow x) = x) :=
  ⟨raise_flatten,flatten_raise⟩

end WeakUnits.Rewriting
