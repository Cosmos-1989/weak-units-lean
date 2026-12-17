module
public import WeakUnits.CutComparison
public import WeakUnits.ComputadWeight

@[expose] public section

/-! # A positive top string with prescribed total, including height zero -/
namespace WeakUnits.Interval
open Words Cutting Join
variable {G C X : Type} {M : Model G C} {K : Book M} {A : Category C}
  {a : C} {R : X → X → Prop} {P : X → Prop}

structure Column (A : Category C) (a : C) where
  n : Nat
  path : Chain A n
  total : path.total = a
  pos : path.Positive

namespace Column
variable (H : Attached K A) (α : Frame (K.R a) R P) (p : Column A a)

theorem ext {p q : Column A a} (e : p.path.edges = q.path.edges) : p = q := by
  rcases p with ⟨m,p,g,_⟩
  rcases q with ⟨n,q,h,_⟩
  change p.edges = q.edges at e
  have same := p.len.symm.trans ((congrArg List.length e).trans q.len)
  subst n
  obtain rfl := Chain.eq_edges e (congrArg A.src (g.trans h.symm))
  rfl

def slot (α : Frame (K.R a) R P) : Slot M a R P :=
  ⟨_,K.eq a,K.D a,α⟩

include H in
theorem exists_flag : ∃ F, (slot α).Labels K.top p.path.edges F := by
  apply ((slot α).available _ _).mp
  have g := p.path.string p.pos H
  rw [p.total] at g
  exact g

noncomputable def flag : Levels R P := (exists_flag H α p).choose

theorem records_flag : Records K.top (K.D a) p.path.edges (α.pull (p.flag H α)) :=
  (exists_flag H α p).choose_spec

theorem unique {p q : Column A a} : p.flag H α = q.flag H α ↔ p = q :=
  ⟨fun e => ext (((slot α).unique _ (p.records_flag H α) (q.records_flag H α)).mpr e),
    fun e => congrArg _ e⟩

theorem onto (F : Levels R P) : ∃ p : Column A a, p.flag H α = F := by
  obtain ⟨l,u⟩ := (slot α).realizes K.top F
  have k := ((slot α).available K.top l).mpr ⟨F,u⟩
  obtain ⟨p,g,b,t⟩ := Chain.realize H k
  let q : Column A a := ⟨_,p,g,t⟩
  exact ⟨q,((slot α).unique K.top (q.records_flag H α) u).mp b⟩

noncomputable def scale : Scale (p.flag H α) p.n :=
  p.path.len ▸ Classical.choice ((slot α).scale K.top (p.records_flag H α))

def pair (i hi) := Chain.split H p.total i hi

theorem marked (i hi x) :
    (p.pair H i hi).mark x = (p.scale H α).cut i hi (α.name x) :=
  congrFun (Chain.computed H p.total p.pos (p.records_flag H α)
    (α.pullScale (p.scale H α)) i hi) x

end Column
end WeakUnits.Interval
