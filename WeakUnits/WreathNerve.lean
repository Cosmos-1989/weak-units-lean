module
public import WeakUnits.WreathLabels

@[expose] public section

/-! # Wreath nerve and functorial change of shape -/
namespace WeakUnits.Interval.Enriched
open Theta Pasting
variable {S : Cat} {A : Enriched S} {X Y Z : Shape S} {x : S.Obj}

noncomputable def pick (A : Enriched S) (f : Hom X Y) (i) : Pick (X.slot i) Y := by
  classical
  exact fun j => if h : Cross f.outer i j then f.inner i j h
    else Classical.choice (A.connected _ _)

theorem picked (A : Enriched S) (f : Hom X Y) {i j} (h : Cross f.outer i j) :
    A.pick f i j = f.inner i j h := by simp [pick,h]

namespace Panel

noncomputable def res (f : Hom X Y) (p : A.Panel Y) : A.Panel X where
  obj i hi := p.obj _ (f.outer.bound i hi)
  col i := ((p.along (A.pick f i)).res f.outer).edge i
  src _ := p.source _ _ _ _ _
  dst _ := p.target _ _ _ _ _

theorem column (f : Hom X Y) (p : A.Panel Y) {i} (u : Pick (X.slot i) Y)
    (h : ∀ j e, u j = f.inner i j e) :
    (p.res f).col i = ((p.along u).res f.outer).edge i := by
  apply p.along_eq
  exact fun j a b => (A.picked f ⟨a,b⟩).trans (h j _).symm

theorem res_vertex (f : Hom X Y) (p : A.Panel Y) (u : Pick x X) (v : Pick x Y) (i hi) :
    ((p.res f).along u).vertex i hi = ((p.along v).res f.outer).vertex i hi := by
  rw [vertex]
  exact (p.vertex v _ (f.outer.bound i hi)).symm

theorem res_edge (f : Hom X Y) (p : A.Panel Y) (u : Pick x X) (v : Pick x Y) (i : Fin X.len)
    (h : ∀ j e, v j = S.mul (u i) (f.inner i j e)) :
    ((p.res f).along u).edge i = ((p.along v).res f.outer).edge i := by
  rw [edge]
  change A.hom.res _ ((p.along (A.pick f i)).part _ _ _ _) = _
  rw [p.part_res]
  apply p.along_eq
  intro j a b
  rw [A.picked f (i := i) (j := j) ⟨a,b⟩,h j ⟨a,b⟩]

theorem res_path (f : Hom X Y) (p : A.Panel Y) (u : Pick x X) (v : Pick x Y)
    (h : ∀ i j e, v j = S.mul (u i) (f.inner i j e)) :
    (p.res f).along u = (p.along v).res f.outer := by
  apply Chain.eq_edge (fun i => res_edge f p u v i (h i))
  rw [Chain.total_src,Chain.total_src]
  exact res_vertex f p u v _ _

theorem ident (p : A.Panel X) : p.res (Theta.unit X) = p := by
  refine ext (fun _ _ => rfl) ?_
  intro i
  change (p.along _).edge i = _
  rw [edge,A.picked _ (self i)]
  exact A.hom.ident _

theorem comp (f : Hom X Y) (g : Hom Y Z) (p : A.Panel Z) :
    (p.res g).res f = p.res (Theta.mul f g) := by
  refine ext (fun _ _ => rfl) ?_
  intro i
  let u := A.pick f i
  let v := A.pick (Theta.mul f g) i
  have edges : ∀ j : Fin Y.len, Cross f.outer i j →
      ((p.res g).along u).edge j = ((p.along v).res g.outer).edge j := by
    intro j h
    apply res_edge
    intro k t
    exact (A.picked (Theta.mul f g) (i := i) (j := k) (compose_cross h t)).trans
      ((component f g i j k h t _).trans (congrArg (fun z => S.mul z _) (A.picked _ h).symm))
  exact Chain.part_eq (res_vertex g p u v _ _) (fun j a b => edges j ⟨a,b⟩)

end Panel

noncomputable def nerve (A : Enriched S) : Site.SetPre (wreath S) where
  obj X := Panel A X
  res := Panel.res
  ident := Panel.ident
  comp := Panel.comp

end WeakUnits.Interval.Enriched
