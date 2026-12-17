module
public import WeakUnits.Ordinary

@[expose] public section

/-!
# Comparing ordinary localizations without a natural left inverse

For two relative functors F and Q, suppose FQ is joined to the identity
on the target by a natural zigzag of weak equivalences. On the source
we only ask for a weak span from each finite diagram to its image by QF.
Only finitely many arrow constraints are imposed at once, so there is no
choice of a natural comparison across different diagrams. The result
is an equivalence of actual categories of localized words.

The construction of the relative functors and spans for the specific
higher categories of the paper is a separate task.
-/
namespace WeakUnits.Ordinary
universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}}

def RelFun.identity (C : Relative) : RelFun C C where
  obj := id
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ w := w

def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  one x := by rw [F.one,G.one]
  mul f g := by rw [F.mul,G.mul]
  weak f h := G.weak _ (F.weak f h)

/-- One typed arrow, packaged so that finite lists can mix endpoints. -/
structure Edge (C : Relative) where
  a : C.Obj
  b : C.Obj
  arrow : C.Hom a b

/-- A diagram on the graph of the selected arrows. No square relations
are needed in its interior. -/
structure Diagram (C : Relative) (K : Edge C → Prop) where
  obj : C.Obj → C.Obj
  map : ∀ e, K e → C.Hom (obj e.a) (obj e.b)

def restrict (F : RelFun C C) (K : Edge C → Prop) : Diagram C K :=
  ⟨F.obj,fun e _ => F.map e.arrow⟩

variable {K : Edge C → Prop} {A B E : Diagram C K}

/-- Objectwise weak comparison commuting along every selected arrow. -/
structure Leg (A B : Diagram C K) where
  atObj : ∀ x, C.Hom (A.obj x) (B.obj x)
  we : ∀ x, C.weak (atObj x)
  square : ∀ e (h : K e),
    C.mul (A.map e h) (atObj e.b) = C.mul (atObj e.a) (B.map e h)

/-- Zigzags of comparisons. The length need not be uniform in K. -/
inductive Linked : Diagram C K → Diagram C K → Prop
  | step {A B : Diagram C K} : Leg A B → Linked A B
  | refl (A : Diagram C K) : Linked A A
  | rev {A B : Diagram C K} : Linked A B → Linked B A
  | join {A B E : Diagram C K} : Linked A B → Linked B E → Linked A E

structure Bridge (A B : Diagram C K) where
  iso : ∀ x, Iso C.loc (A.obj x) (B.obj x)
  square : ∀ e (h : K e),
    C.loc.mul (C.embed.map (A.map e h)) (iso e.b).to =
      C.loc.mul (iso e.a).to (C.embed.map (B.map e h))

theorem Linked.bridge (p : Linked A B) : Nonempty (Bridge A B) := by
  induction p with
  | step L =>
    refine ⟨⟨fun x => C.invert _ (L.we x),?_⟩⟩
    intro e h
    exact (C.embed.mul _ _).symm.trans
      ((congrArg (fun a => C.embed.map a) (L.square e h)).trans (C.embed.mul _ _))
  | refl A =>
    exact ⟨⟨fun x => .refl _,fun _ _ => (C.loc.right _).trans (C.loc.left _).symm⟩⟩
  | rev _ ih =>
    obtain ⟨L⟩ := ih
    exact ⟨⟨fun x => (L.iso x).symm,fun e h => Iso.flip _ _ (L.square e h)⟩⟩
  | join _ _ ih jh =>
    obtain ⟨L⟩ := ih
    obtain ⟨M⟩ := jh
    refine ⟨⟨fun x => (L.iso x).trans (M.iso x),?_⟩⟩
    intro e h
    simp only [Iso.trans]
    erw [← C.loc.assoc,L.square e h,C.loc.assoc,M.square e h,C.loc.assoc]; rfl

/-- Comparisons local in the list of constrained edges. At vertices off
the list the only requirement is a point comparison. -/
def FiniteTest (F : RelFun C D) (Q : RelFun D C) : Prop :=
  ∀ l : List (Edge C), Linked (restrict (.identity C) (fun e => e ∈ l))
    (restrict (F.follow Q) (fun e => e ∈ l))

/-- On the complete side one natural zigzag works on all arrows. -/
def GlobalTest (F : RelFun C D) (Q : RelFun D C) : Prop :=
  Linked (restrict (.identity D) (fun _ => True)) (restrict (Q.follow F) (fun _ => True))

def edges {x y} : C.Word x y → List (Edge C)
  | .arrow f => [⟨_,_,f⟩]
  | .undo f _ => [⟨_,_,f⟩]
  | .join p q => edges p ++ edges q

variable (F : RelFun C D) (Q : RelFun D C)

theorem through_word
    (L : Bridge (restrict (.identity C) K) (restrict (F.follow Q) K))
    {a b : C.Obj} (p : C.Word a b) (ok : ∀ e ∈ edges p, K e) :
    let f := Quotient.mk (C.equations _ _) p
    C.loc.mul f (L.iso b).to = C.loc.mul (L.iso a).to (Q.induced.map (F.induced.map f)) := by
  induction p with
  | arrow f => exact L.square ⟨_,_,f⟩ (ok _ List.mem_cons_self)
  | undo f w =>
    exact Iso.back _ _ (C.invert f w)
      (C.invert (Q.map (F.map f)) (Q.weak _ (F.weak f w)))
      (L.square ⟨_,_,f⟩ (ok _ List.mem_cons_self))
  | join p q ih jh =>
    have u := ih (fun e h => ok e (List.mem_append_left _ h))
    have v := jh (fun e h => ok e (List.mem_append_right _ h))
    let f := Quotient.mk (C.equations _ _) p
    let g := Quotient.mk (C.equations _ _) q
    change C.loc.mul (C.loc.mul f g) _ =
      C.loc.mul _ (Q.induced.map (F.induced.map (C.loc.mul f g)))
    dsimp only at u v
    erw [C.loc.assoc,v,← C.loc.assoc,u,C.loc.assoc,F.induced.mul,Q.induced.mul] <;> rfl


/-- Faithfulness uses a single finite list, covering the two words. -/
theorem faithful (small : FiniteTest F Q) (a b : C.Obj) :
    Function.Injective (F.induced.map (a := a) (b := b)) := by
  intro x y
  induction x using Quotient.inductionOn with | _ p =>
  induction y using Quotient.inductionOn with | _ q =>
  intro e
  obtain ⟨L⟩ := (small (edges p ++ edges q)).bridge
  apply (L.iso b).cancel
  have u := through_word F Q L p (fun _ h => List.mem_append_left _ h)
  have v := through_word F Q L q (fun _ h => List.mem_append_right _ h)
  exact u.trans ((congrArg (fun k => C.loc.mul (L.iso a).to (Q.induced.map k)) e).trans v.symm)

/-- A natural isomorphism out of the identity makes the compared
endomorphism full, with explicit conjugation as preimage. -/
theorem conjugate {A : Category} (T : A.Obj → A.Obj)
    (m : ∀ {a b}, A.Hom a b → A.Hom (T a) (T b))
    (p : ∀ a, Iso A a (T a))
    (h : ∀ {a b} (f : A.Hom a b), A.mul f (p b).to = A.mul (p a).to (m f))
    {a b} (z : A.Hom (T a) (T b)) : ∃ f : A.Hom a b, m f = z := by
  let f := A.mul (A.mul (p a).to z) (p b).inv
  refine ⟨f,?_⟩
  have e := congrArg (fun t => A.mul (p a).inv t) (h f)
  dsimp only [f] at e
  rw [← A.assoc (p a).inv (p a).to, (p a).counit, A.left,
    A.assoc _ (p b).inv, (p b).counit, A.right, ← A.assoc, (p a).counit, A.left] at e
  exact e.symm

theorem full_of_composite {A B : Category} (f : Fun A B) (g : Fun B A)
    (p : ∀ a, Iso A a (g.obj (f.obj a)))
    (h : ∀ {a b} (z : B.Hom (f.obj (g.obj a)) (f.obj (g.obj b))),
      ∃ u : B.Hom a b, f.map (g.map u) = z)
    (a b : A.Obj) : Function.Surjective (f.map (a := a) (b := b)) := by
  intro k
  obtain ⟨u,hu⟩ := h (B.mul (B.mul (f.map (p a).inv) k) (f.map (p b).to))
  refine ⟨A.mul (A.mul (p a).to (g.map u)) (p b).inv,?_⟩
  rw [f.mul,f.mul,hu,← B.assoc (f.map (p a).to),
    ← B.assoc (f.map (p a).to),← f.mul, (p a).unit, f.one, B.left,
    B.assoc,← f.mul,(p b).unit,f.one,B.right]

/-- Finite spans on the source and a global comparison on the target
suffice for an equivalence of ordinary localizations. -/
theorem ordinary_comparison (small : FiniteTest F Q) (big : GlobalTest F Q) :
    Equivalence F.induced := by
  obtain ⟨L⟩ := (small []).bridge
  obtain ⟨R⟩ := big.bridge
  refine ⟨fun a b => ⟨faithful F Q small a b,?_⟩,fun y => ⟨Q.obj y,⟨R.iso y⟩⟩⟩
  apply full_of_composite F.induced Q.induced L.iso _ a b
  have nat {x y : D.Obj} (t : D.loc.Hom x y) :
      D.loc.mul t (R.iso y).to = D.loc.mul (R.iso x).to
        (F.induced.map (Q.induced.map t)) := by
    induction t using Quotient.inductionOn with | _ p =>
    exact through_word Q F R p (fun _ _ => trivial)
  intro x y z
  exact conjugate (A := D.loc) (fun x => F.obj (Q.obj x))
    (fun f => F.induced.map (Q.induced.map f)) R.iso nat z


/-- Cancellation of an equivalence on the right of a span. This uses
chosen lifts of objects, but the hypotheses make no such choice. -/
theorem via_common_target {A B E : Category} (f : Fun A E) (g : Fun B E)
    (hf : Equivalence f) (hg : Equivalence g) :
    ∃ k : Fun A B, Equivalence k ∧ ∃ p : ∀ a, Iso E (f.obj a) (g.obj (k.obj a)),
      ∀ {a b} (x : A.Hom a b), E.mul (f.map x) (p b).to =
        E.mul (p a).to (g.map (k.map x)) := by
  let k (a : A.Obj) := Classical.choose (hg.2 (f.obj a))
  let p (a : A.Obj) : Iso E (f.obj a) (g.obj (k a)) :=
    Classical.choice (Classical.choose_spec (hg.2 (f.obj a)))
  let tr {a b} (x : A.Hom a b) :=
    E.mul (E.mul (p a).inv (f.map x)) (p b).to
  let j {a b} (x : A.Hom a b) := Classical.choose ((hg.1 (k a) (k b)).2 (tr x))
  have hj {a b} (x : A.Hom a b) : g.map (j x) = tr x :=
    Classical.choose_spec ((hg.1 (k a) (k b)).2 (tr x))
  have one (a : A.Obj) : j (A.one a) = B.one (k a) := by
    apply (hg.1 _ _).1
    rw [hj,g.one]
    unfold tr
    rw [f.one,E.right,(p a).counit]
  have mul {a b c} (x : A.Hom a b) (y : A.Hom b c) : j (A.mul x y) = B.mul (j x) (j y) := by
    apply (hg.1 _ _).1
    rw [hj,g.mul,hj,hj]
    unfold tr
    simp only [f.mul,E.assoc]
    rw [← E.assoc (p b).to (p b).inv,(p b).unit,E.left]
  let K : Fun A B := ⟨k,j,one,mul⟩
  have sq {a b} (x : A.Hom a b) :
      E.mul (f.map x) (p b).to = E.mul (p a).to (g.map (j x)) := by
    rw [hj]
    unfold tr
    rw [← E.assoc,← E.assoc,(p a).unit,E.left]
  refine ⟨K, ⟨fun a b => ⟨?_,?_⟩,?_⟩,p,sq⟩
  · intro x y e
    apply (hf.1 a b).1
    apply (p b).cancel
    exact (sq x).trans ((congrArg (fun t => E.mul (p a).to (g.map t)) e).trans (sq y).symm)
  · intro y
    obtain ⟨x,hx⟩ := (hf.1 a b).2 (E.mul (E.mul (p a).to (g.map y)) (p b).inv)
    refine ⟨x,(hg.1 _ _).1 ?_⟩
    change g.map (j x) = g.map y
    rw [hj]
    unfold tr
    rw [hx,← E.assoc (p a).inv,← E.assoc (p a).inv,(p a).counit,
      E.left,E.assoc,(p b).counit,E.right]
  · intro b
    obtain ⟨a,⟨t⟩⟩ := hf.2 (g.obj b)
    let i := t.trans (p a)
    obtain ⟨r,hr⟩ := (hg.1 b (k a)).2 i.to
    obtain ⟨s,hs⟩ := (hg.1 (k a) b).2 i.inv
    refine ⟨a,⟨⟨r,s,(hg.1 _ _).1 ?_, (hg.1 _ _).1 ?_⟩⟩⟩
    · rw [g.mul,hr,hs,g.one,i.unit]
    · rw [g.mul,hs,hr,g.one,i.counit]

/-- The ordinary comparison criterion applied twice. The two source
categories may have unrelated objects, morphisms and universes. -/
theorem ordinary_cospan {E : Relative} (G : RelFun E D) (R : RelFun D E)
    (left : FiniteTest F Q) (right : GlobalTest F Q)
    (left' : FiniteTest G R) (right' : GlobalTest G R) :
    ∃ k : Fun C.loc E.loc, Equivalence k := by
  obtain ⟨k,h,_⟩ := via_common_target F.induced G.induced
    (ordinary_comparison F Q left right) (ordinary_comparison G R left' right')
  exact ⟨k,h⟩

end WeakUnits.Ordinary
