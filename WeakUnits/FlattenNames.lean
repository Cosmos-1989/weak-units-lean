module
public import WeakUnits.LiftRenaming

@[expose] public section

/-! # Naming the new symbols in the enlarged two-dimensional alphabet -/
namespace WeakUnits.Rewriting
variable {P : Rules} {Z : Three P} {I J : Type} {A B : Signature P.Edge}

theorem Enumerates.map_ext {p : List I} (h : Enumerates p) {f g : I → J}
    (e : p.map f = p.map g) : f = g :=
  funext fun i => List.map_inj_left.mp e i (h.2 i)

theorem Enumerates.matching {p : List I} {q : List J} (h : Enumerates p)
    (k : Enumerates q) (e : p.length = q.length) :
    ∃ (g : J → I) (f : I → J), q.map g = p ∧ p.map f = q ∧
      (∀ j, f (g j) = j) ∧ ∀ i, g (f i) = i := by
  obtain ⟨g,m⟩ := Marked.align k.1 k.2 e.symm
  obtain ⟨f,n⟩ := Marked.align h.1 h.2 e
  have a : f ∘ g = id := k.map_ext (by rw [← List.map_map,m,n,List.map_id])
  have b : g ∘ f = id := h.map_ext (by rw [← List.map_map,n,m,List.map_id])
  exact ⟨g,f,m,n,congrFun a,congrFun b⟩

theorem injection_of_inverse {f : I → J} {g : J → I} (h : ∀ j, f (g j) = j) :
    Function.Injective g :=
  fun _ _ e => (h _).symm.trans ((congrArg f e).trans (h _))

namespace Rename
def onHoles (F : Rename A B) : Rename (slots P A) (slots P B) where
  box := Sum.map F.box id
  src := by rintro (i|a); exact F.src i; rfl
  dst := by rintro (i|a); exact F.dst i; rfl

theorem mapped_holes (F : Rename A B) (l : History (slots P A).rules) :
    holes (F.onHoles.word l) = (holes l).map F.box := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rcases s with ⟨u,i|b,v⟩
    · exact congrArg (List.cons (F.box i)) ih
    · exact ih

theorem onHoles_unique (F : Rename A B) {l k : History (slots P A).rules}
    (e : F.onHoles.word l = F.onHoles.word k) (m : holes l = holes k) : l = k := by
  induction l generalizing k with
  | nil => cases k <;> first | rfl | cases e
  | cons x l ih =>
    cases k with
    | nil => cases e
    | cons y k =>
      obtain ⟨a,b⟩ := List.cons.inj e
      rcases x with ⟨u,i|r,v⟩ <;> rcases y with ⟨w,j|t,z⟩ <;>
        simp only [onHoles,step,Sum.map_inl,Sum.map_inr,Step.mk.injEq,Sum.inl.injEq,
          Sum.inr.injEq,id_eq,reduceCtorEq,and_false,false_and] at a
      · obtain ⟨rfl,_,rfl⟩ := a
        obtain ⟨rfl,k'⟩ := List.cons.inj m
        rw [ih b k']
      · obtain ⟨rfl,rfl,rfl⟩ := a
        rw [ih b m]

theorem onHoles_lift (F : Rename A B) {l : History (slots P B).rules} {p : List A.Box}
    (h : p.map F.box = holes l) :
    ∃ k, F.onHoles.word k = l ∧ holes k = p := by
  induction l generalizing p with
  | nil =>
    have e : p = [] := List.map_eq_nil_iff.mp h
    exact ⟨[],rfl,e.symm⟩
  | cons x l ih =>
    rcases x with ⟨u,i|r,v⟩
    · obtain ⟨a,p',rfl,rfl,f⟩ := List.map_eq_cons_iff.mp h
      obtain ⟨k,rfl,rfl⟩ := ih f
      exact ⟨⟨u,.inl a,v⟩::k,rfl,rfl⟩
    · obtain ⟨k,rfl,rfl⟩ := ih h
      exact ⟨⟨u,.inr r,v⟩::k,rfl,rfl⟩

end Rename

namespace Three

abbrev enlarged (Z : Three P) := (slots P Z.shape).rules

def bar (Z : Three P) (r : I → Z.shape.Box) : Rename (Z.arity r) Z.shape :=
  ⟨r,fun _ => rfl,fun _ => rfl⟩

end Three

namespace Cube
noncomputable def flat (C : Cube Z I) : Cell Z.enlarged :=
  (Z.bar C.rule).onHoles.fill.act C.ctx.cell

theorem flat_path (C : Cube Z I) {p : Path (slots P (Z.arity C.rule)).rules}
    (e : C.ctx.cell = Cell.ofPath p) :
    C.flat = Cell.ofPath ((Z.bar C.rule).onHoles.path p) := by
  rw [flat,e,Fill.act_mk,Rename.fill_path]

theorem trace {C : Cube Z I} {p : Path Z.enlarged} (e : C.flat = Cell.ofPath p) :
    ∃ q, C.ctx.cell = Cell.ofPath q ∧ (Z.bar C.rule).onHoles.path q = p ∧
      Enumerates (holes q.steps) ∧ (holes q.steps).map C.rule = holes p.steps := by
  obtain ⟨q,g,rfl⟩ := (Z.bar C.rule).onHoles.represent e
  exact ⟨q,g,rfl,Context.linear g,((Z.bar C.rule).mapped_holes q.steps).symm⟩

theorem generate (x : Cell Z.enlarged) : ∃ (n : Nat) (C : Cube Z (Fin n)), C.flat = x := by
  obtain ⟨p,rfl⟩ := x.rep
  let q := holes p.steps
  let r := q.get
  have m : (List.finRange q.length).map (Z.bar r).box = holes p.steps := by
    apply List.ext_getElem
    · simp [q]
    intro i h k
    simp [Three.bar,r,q]
  obtain ⟨l,e,w⟩ := (Z.bar r).onHoles_lift m
  let t : Path (slots P (Z.arity r)).rules :=
    ⟨p.src,p.dst,l,(Z.bar r).onHoles.reflects (by rw [e]; exact p.runs)⟩
  have h : Linear t.steps := by
    change Enumerates (holes l)
    rw [w]; exact ⟨List.nodup_finRange _,List.mem_finRange⟩
  let C : Cube Z (Fin q.length) := ⟨r,Context.ofPath t h⟩
  refine ⟨_,C,(C.flat_path (p := t) rfl).trans ?_⟩
  exact Cell.eq.mpr ⟨rfl,show Exchange ((Z.bar r).onHoles.word l) p.steps by
    rw [e]; exact .refl _⟩
end Cube

end WeakUnits.Rewriting
