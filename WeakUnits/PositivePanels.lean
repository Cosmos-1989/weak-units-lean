module
public import WeakUnits.NerveDegeneracy

@[expose] public section

/-! # Exact test for nondegeneracy in the enriched wreath nerve -/
namespace WeakUnits.Interval.Enriched.Panel
open Theta Pasting Theta.Collapse Theta.Collapse.Wreath Theta.Support.Wreath
variable {S : Cat} {D : Support S} {A : Enriched S} {X Y : Shape S}
  (H : Collapse S D) {p : A.Panel X}

def Proper (p : A.Panel X) := ∀ i, ¬ (A.cat _).Idle (p.col i)

theorem joint_idle (q : A.Panel Y) {f : Hom X Y} {i} (e : Joint f.outer i) :
    (A.cat _).Idle ((q.res f).col i) := Chain.constant (q.along (A.pick f i)) e

theorem pick_idle {i} (e : (A.cat _).Idle (p.col i)) {x} (v : Pick x X) :
    (A.cat _).Idle ((p.along v).edge i) := by
  rw [edge]
  change p.col i = A.unit (A.src (p.col i)) at e
  change A.hom.res _ _ = A.unit (A.src (A.hom.res _ _))
  rw [A.domain]
  exact (congrArg (A.hom.res _) e).trans (A.id_res _ _)

theorem collapse_idle {i} (e : (A.cat _).Idle (p.col i)) :
    ∃ f : Hom X X, f ≠ Theta.unit X ∧ p.res f = p := by
  let r := fun (j k : Fin X.len) (_ : Cross (merge i) j k) =>
    if h : j = k then h ▸ S.unit (X.slot j)
    else Classical.choice (A.connected (X.slot j) (X.slot k))
  let f : Hom X X := ⟨merge i,r⟩
  refine ⟨f,fun h => merge_diff i (congrArg Hom.outer h),ext ?_ ?_⟩
  · intro j hj
    let v := A.pick f i
    have u := congrArg (fun t => Chain.vertex t j hj) ((p.along v).repeat (pick_idle e v))
    exact (p.vertex v _ ((merge i).bound j hj)).symm.trans (u.trans (p.vertex v j hj))
  intro j
  let v := A.pick f j
  change ((p.along v).res (merge i)).edge j = _
  rw [(p.along v).repeat (pick_idle e v),edge]
  by_cases h : j = i
  · subst j
    change p.col i = A.unit (A.src (p.col i)) at e
    exact (congrArg (A.hom.res _) e).trans ((A.id_res _ _).trans e.symm)
  have t : Cross f.outer j j := by
    change Cross (merge i) j j
    have : j.val ≠ i.val := fun eq => h (Fin.ext eq)
    simp only [Cross,merge]; split <;> split <;> omega
  have u : v j = S.unit (X.slot j) := (A.picked _ t).trans (by simp [f,r])
  rw [u,A.hom.ident]

theorem res_cols (p : A.Panel X) (r : ∀ i, S.hom (X.slot i) (X.slot i)) (i) :
    (p.res (cols r)).col i = A.hom.res (r i) (p.col i) := by
  change (p.along _).edge i = _
  rw [edge,A.picked _ (self i)]
  rfl

include H in
theorem col_nondegenerate (h : Nondegenerate (Support.wreathSystem D) A.nerve p) (i) :
    Nondegenerate D A.hom (p.col i) := by
  apply detected H
  intro r er
  let d := fun j : Fin X.len => if u : i = j then u ▸ r else S.unit (X.slot j)
  have di : d i = r := by simp [d]
  have same : p.res (cols d) = p := by
    refine ext (fun _ _ => rfl) ?_
    intro j
    rw [res_cols]
    by_cases v : i = j
    · subst j; rw [di,er]
    simp only [d,dite_eq_right v]
    exact A.hom.ident _
  have eq : cols d = Theta.unit X := (wreathClosed H).stabilizer h same
  exact di.symm.trans (inner_eq eq i i (self _) (self _))

theorem unchanged (p : A.Panel X) {f : Hom X X} (e : f.outer = Arrow.ident X.len)
    {i} (u : Cross f.outer i i) : (p.res f).col i = A.hom.res (f.inner i i u) (p.col i) := by
  change ((p.along (A.pick f i)).res f.outer).edge i = _
  rw [e,Chain.res_id,edge,A.picked _ u]

include H in
theorem nondegenerate_iff : Nondegenerate (Support.wreathSystem D) A.nerve p ↔
    p.Proper ∧ ∀ i, Nondegenerate D A.hom (p.col i) := by
  constructor
  · intro h
    refine ⟨fun i e => ?_,col_nondegenerate H h⟩
    obtain ⟨f,ne,g⟩ := collapse_idle e
    exact ne ((wreathClosed H).stabilizer h g)
  rintro ⟨u,v⟩
  apply detected (wreathClosed H)
  intro f h
  change Hom X X at f
  change p.res f = p at h
  by_cases eo : f.outer = Arrow.ident X.len
  · apply Hom.ext eo
    intro i j a b
    obtain rfl := cross_id (i := i) (j := j) b
    exact H.stabilizer (v i) ((p.unchanged eo a).symm.trans (congrArg (·.col i) h))
  obtain ⟨i,r⟩ := repeat_slot _ eo
  have idle := joint_idle p (f := f) (i := i) r
  rw [h] at idle
  exact (u i idle).elim

end WeakUnits.Interval.Enriched.Panel
