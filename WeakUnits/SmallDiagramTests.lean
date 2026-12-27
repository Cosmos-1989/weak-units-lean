module
public import WeakUnits.RealizedCoverage

@[expose] public section

/-! # Extending a comparison on selected objects to a finite word test -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section


variable {C : Relative.{1,0}}
namespace SmallTests

variable {G : RelFun C C} {I : Type}

def full (x : I → C.Obj) : Category.{0,0} where
  Obj := I
  Hom i j := C.Hom (x i) (x j)
  one _ := C.one _
  mul := C.mul
  left := C.left
  right := C.right
  assoc := C.assoc

def inclusion (x : I → C.Obj) : Ordinary.Fun (full x) C.toCategory where
  obj := x
  map f := f
  one _ := rfl
  mul _ _ := rfl

structure Legs (G : RelFun C C) (a : C.Obj) where
  middle : C.Obj
  fst : C.Hom middle a
  snd : C.Hom middle (G.obj a)
  left : C.weak fst
  right : C.weak snd

def Match {a b : C.Obj} (p : Legs G a) (q : Legs G b) (f : C.Hom a b) : Prop :=
  ∃ g : C.Hom p.middle q.middle,
    C.mul g q.fst = C.mul p.fst f ∧ C.mul g q.snd = C.mul p.snd (G.map f)

def All (G : RelFun C C) : Prop :=
  ∀ {I : Type} (x : I → C.Obj), ∃ t : ∀ i, Legs G (x i),
    ∀ i j (f : C.Hom (x i) (x j)), Match (t i) (t j) f

theorem points (q : All G) (a : C.Obj) : Nonempty (Legs G a) := by
  obtain ⟨t,_⟩ := q (fun _ : Unit => a)
  exact ⟨t ()⟩

theorem choose_legs (q : All G) (x : I → C.Obj) :
    ∃ t : ∀ a, Legs G a, ∀ a b, (∃ i, x i = a) → (∃ i, x i = b) →
      ∀ f : C.Hom a b, Match (t a) (t b) f := by
  obtain ⟨p,m⟩ := q x
  have available (a : C.Obj) : ∃ u : Legs G a, (∃ i, x i = a) →
      ∃ (j : I) (e : x j = a), e ▸ p j = u := by
    by_cases h : ∃ i, x i = a
    · obtain ⟨i,rfl⟩ := h
      exact ⟨p i,fun _ => ⟨i,rfl,rfl⟩⟩
    exact ⟨Classical.choice (points q a),fun l => (h l).elim⟩
  refine ⟨fun a => (available a).choose,?_⟩
  intro a b i j f
  obtain ⟨r,rfl,e⟩ := (available a).choose_spec i
  obtain ⟨s,rfl,g⟩ := (available b).choose_spec j
  dsimp only
  rw [← e,← g]
  exact m r s f


theorem finite (q : All G) (l : List (Edge C)) :
    Linked (Ordinary.restrict (.identity C) (fun e => e ∈ l))
      (Ordinary.restrict G (fun e => e ∈ l)) := by
  let x := l.map Edge.a ++ l.map Edge.b
  obtain ⟨t,h⟩ := choose_legs q x.get
  have m (e : Edge C) (k : e ∈ l) : Match (t e.a) (t e.b) e.arrow :=
    h e.a e.b (List.mem_iff_get.mp (List.mem_append_left _ (List.mem_map.mpr ⟨e,k,rfl⟩)))
      (List.mem_iff_get.mp (List.mem_append_right _ (List.mem_map.mpr ⟨e,k,rfl⟩))) e.arrow
  let M : Ordinary.Diagram C (fun e => e ∈ l) :=
    ⟨fun a => (t a).middle,fun e k => (m e k).choose⟩
  exact .join (B := M) (.rev (.step ⟨fun a => (t a).fst,fun a => (t a).left,
    fun e k => (m e k).choose_spec.1⟩)) (.step ⟨fun a => (t a).snd,fun a => (t a).right,
      fun e k => (m e k).choose_spec.2⟩)

theorem realization : All (realizationFunctor.follow sectionFunctor) := by
  intro I x
  obtain ⟨M,⟨l⟩,⟨r⟩⟩ := ModelDiagram.realized_span (inclusion x)
  exact ⟨fun i => ⟨M.obj i,l.val i,r.val i,l.weak i,r.weak i⟩,
    fun _ _ f => ⟨M.map f,l.natural f,r.natural f⟩⟩

theorem words : FiniteTest realizationFunctor sectionFunctor := finite realization

/-- Full faithfulness on all localized words and essential surjectivity. -/
theorem ordinary : Ordinary.Equivalence realizationFunctor.induced :=
  ordinary_comparison realizationFunctor sectionFunctor words section_chain.global

end SmallTests

end
end WeakUnits.Theta.Indexed
