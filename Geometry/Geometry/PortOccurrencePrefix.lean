module
public import Geometry.PortOccurrenceCuts

@[expose] public section

/-! # Prefix ranks on the underlying subdivision events -/

namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}

open Factorizations
variable (p : C.Two x y)

theorem index_at (r : Extension (planeBook P) p.val) (i : Events (planeBook P) p.val) :
    (word r.val).idxOf i.name = (r.val i).val := by
  have d := (word_perm r.val).nodup ((planeBook P).D p.val).nodup
  have h : (r.val i).val < (word r.val).length := by
    rw [word,List.length_ofFn]
    exact (r.val i).isLt
  have g : (word r.val)[(r.val i).val] = i.name := by
    unfold word
    rw [List.getElem_ofFn]
    change (names (planeBook P) p.val) (r.val.symm (r.val i)) = _
    rw [r.val.symm_apply_apply]
    rfl
  have u := d.idxOf_getElem _ h
  rwa [g] at u

theorem support (u : Factor p) (r : Extension (planeBook P) p.val)
    {l k : History P} (h : (planar p r).val = l ++ k) (f : u.first.val.Presents l)
    (g : u.last.val.Presents k) (i : Events (planeBook P) p.val) :
    i ∈ closed p u ↔ (r.val i).val < l.length := by
  have m : Split (planeBook P).top ((planeBook P).D p.val) u.first.val u.last.val
      (initial (word r.val) l.length) :=
    ⟨(forget p u).seq,_,_,_,(recorded _ _ _).mpr ((planar_iff p r _).mp h),f,g,rfl⟩
  change (forget p u).mark i.name = true ↔ _
  rw [Split.unique _ _ (forget p u).split m,initial,decide_eq_true_iff,index_at]

end
end WeakUnits.Geometry.Occurrence.Plane
