module
public import WeakUnits.ScriptEvents
public import WeakUnits.BoardCuts

@[expose] public section

/-! # Restricting a cut of a three-arrow to either factor of a lower product -/
namespace WeakUnits.Rewriting
open Words Orders Cutting Factorizations Marked
variable {P : Rules} {Z : Three P} {I J : Type} {a b c f g h : Cell3 Z} {d : Axis}
  {s : Script Z I} {t : Script Z J}

theorem Cell3.Presents.run {l} (m : a.Presents l) : Run3 a.src l a.dst := by
  obtain ⟨p,rfl,rfl⟩ := m
  exact p.runs

theorem Axis.presents {l k} (m : a.Presents l) (n : b.Presents k) (e : d.Fits a.src b.src) :
    (d.lower a b).Presents (d.steps b.src a.dst l k) := by
  obtain ⟨p,rfl,rfl⟩ := m
  obtain ⟨q,rfl,rfl⟩ := n
  rw [lower_mk d p q e]
  exact ⟨_,rfl,rfl⟩

variable [DecidableEq I] [DecidableEq J]

theorem Marked.Realizes.describe (r : Realizes s g) {u} (h : Split (top3 Z) r.events a b u) :
    ∃ p q, Reach s (p ++ q) ∧ a.Presents (plain p) ∧ b.Presents (plain q) ∧
      initial (labels p ++ labels q) (labels p).length = u := by
  obtain ⟨_,_,l,k,⟨w,t,e,rfl⟩,b,c,rfl⟩ := h
  obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp e
  subst l k
  exact ⟨_,_,t,b,c,by simp [labels]⟩

theorem Marked.Realizes.paired (r : Realizes s g) (v : Realizes t h) (e : d.Fits g.src h.src)
    {u w} (j : Split (top3 Z) r.events a b u) (k : Split (top3 Z) v.events c f w) :
    Split (top3 Z) (r.product v e).events (d.lower a c) (d.lower b f) (Sum.elim u w) := by
  obtain ⟨p,q,m,ap,bq,rfl⟩ := r.describe j
  obtain ⟨l,n,y,cl,fn,rfl⟩ := v.describe k
  obtain ⟨x,rfl⟩ := j.1
  obtain ⟨z,rfl⟩ := k.1
  have fit : d.Fits a.src c.src := by
    rwa [Cell3.src_seq x,Cell3.src_seq z] at e
  have fit' : d.Fits b.src f.src := by rw [← x,← z]; exact fit.both
  have s₁ := Axis.presents ap cl fit
  have s₂ := Axis.presents bq fn fit'
  have mid : (d.lower a c).dst = (d.lower b f).src := by
    rw [Axis.dst_lower fit,Axis.src_lower fit',x,z]
  refine ⟨⟨mid,(Axis.interchange fit x z).symm⟩,
    sumList (labels p) (labels l) ++ sumList (labels q) (labels n),_,_,?_,s₁,s₂,?_⟩
  · have pre := Weave.packed d ap.run cl.run
    have post := Weave.packed d bq.run fn.run
    have all := WeaveAppend pre ap.run cl.run (show Weave d a.dst c.dst q n
      (d.packed f.src b.dst q n) from by rw [x,z]; exact post)
    refine ⟨d.packed c.src a.dst p l ++ d.packed f.src b.dst q n,(Weave.histories e r.runs v.runs).mpr ⟨_,_,m,y,?_⟩,?_,?_⟩
    · rw [Cell3.src_seq x,Cell3.src_seq z]
      exact all
    · simp only [plain_append,Axis.plain_packed]
    · simp only [labels_append,Axis.labels_packed]
  have size : (d.steps c.src a.dst (plain p) (plain l)).length =
      (sumList (labels p) (labels l)).length := by simp [Axis.steps,Slot.carry,plain,sumList,labels]
  rw [size,sum_initial]

end WeakUnits.Rewriting
