module
public import WeakUnits.NerveComparison
public import WeakUnits.TamsamaniTransfer
public import WeakUnits.TamsamaniLifting

@[expose] public section

/-!
# The zero-dimensional comparison of §15

At dimension zero we use simplicial sets whose map to components has
boundary lifting. Equivalences are the maps inducing bijections on π₀.
The discrete inclusion and π₀ have explicit natural weak comparisons with
both identities. We derive equivalences of ordinary localizations and
bijections on the comparison classes of every relative nerve test.
-/

namespace WeakUnits.Tamsamani.Zero
open WeakUnits.Ordinary WeakUnits.CutMaps
universe u
variable {A B : Type u} {X Y : Space.{u} 0}

def Bij (f : A → B) := Function.Injective f ∧ Function.Surjective f

/-- Discrete simplicial set. -/
def pointwise (A : Type u) : Space 0 where
  pt _ _ := A
  res _ _ := id
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def onSets (f : A → B) : Hom (pointwise A) (pointwise B) := ⟨fun x => f x,fun _ _ _ => rfl⟩

theorem discrete_path {p : Shape 0} {x y : A}
    (h : Components.Path (edges (pointwise A) p) x y) : x = y := by
  induction h with
  | step e =>
    obtain ⟨_,rfl,rfl⟩ := e
    rfl
  | rev _ ih => exact ih.symm
  | concat _ _ ih jh => exact ih.trans jh

def element (A : Type u) (p : Shape 0) : Pc (pointwise A) p → A :=
  Quotient.lift id (fun _ _ h => discrete_path h)

theorem singleton_bij (A : Type u) (p : Shape 0) : Bij (cls (pointwise A) (p := p)) := by
  constructor
  · intro x y e
    exact discrete_path (Quotient.exact e)
  · intro c
    exact Quotient.exists_rep c

/-- For a discrete target even an empty boundary has a specified
component. This determines the filler in every degree. -/
theorem discrete_fills (A : Type u) (p : Shape 0) : Fills (pointwise A) p := by
  intro c l b
  obtain ⟨x,rfl⟩ := (singleton_bij A p).2 c
  refine ⟨x,rfl,?_⟩
  intro k d h
  exact (singleton_bij A p).1 (b.fixed d h).symm

/-- Constant restriction to the component of the first vertex. -/
def unit (X : Space 0) : Hom X (pointwise (Pc X (zero 0))) where
  app x := cls X (atVertex X 0 x)
  nat := by
    intro p q k l a s x
    have eq := (vertex_res a s 0 x).trans (X.ident (atVertex X (s.app 0) x))
    exact (congrArg (cls X (p := p)) eq).trans (same_class x (s.app 0) 0)

theorem unit_vertex (x : X.pt (zero 0) 0) : (unit X).app x = cls X x :=
  projection_on_vertices x

/-- On π₀ the unit is the canonical map to the components of a discrete set. -/
theorem unit_weak (X : Space 0) : Bij (pcMap (unit X) (zero 0)) := by
  have e : pcMap (unit X) (zero 0) = cls (pointwise (Pc X (zero 0))) (p := zero 0) := by
    funext z
    induction z using Quotient.inductionOn with
    | _ x => exact congrArg (cls _ (p := zero 0)) (unit_vertex x)
  rw [e]
  exact singleton_bij _ _

theorem unit_natural (f : Hom X Y) :
    f.comp (unit Y) = (unit X).comp (onSets (pcMap f (zero 0))) := by
  apply Hom.ext
  intro p k x
  exact congrArg (cls Y (p := zero 0)) (f.nat (Op.ident _) (Delta.point 0) x).symm

theorem discrete_weak (f : A → B) (h : Bij f) :
    Bij (pcMap (onSets f) (zero 0)) := by
  constructor
  · intro c d
    obtain ⟨x,rfl⟩ := (singleton_bij A _).2 c
    obtain ⟨y,rfl⟩ := (singleton_bij A _).2 d
    intro e
    exact congrArg (cls (pointwise A) (p := zero 0)) (h.1 ((singleton_bij B _).1 e))
  · intro d
    obtain ⟨y,rfl⟩ := (singleton_bij B _).2 d
    obtain ⟨x,rfl⟩ := h.2 y
    exact ⟨cls (pointwise A) (p := zero 0) x,rfl⟩

/-- Relative category of sets and bijections. -/
def sets : Ordinary.Relative.{u+1,u} where
  Obj := Type u
  Hom A B := A → B
  one _ := id
  mul f g := g ∘ f
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := Bij f

/-- Relative category of simplicial zero-types, with maps detected on π₀. -/
def spaces : Ordinary.Relative.{u+1,u} where
  Obj := {X : Space.{u} 0 // ∀ p, Fills X p}
  Hom X Y := Hom X.val Y.val
  one X := Hom.id X.val
  mul f g := Hom.comp f g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := Bij (pcMap f (zero 0))

def j : RelFun sets.{u} spaces.{u} where
  obj A := ⟨pointwise A,discrete_fills A⟩
  map f := onSets f
  one _ := rfl
  mul _ _ := rfl
  weak f h := discrete_weak f h

def pi : RelFun spaces.{u} sets.{u} where
  obj X := Pc X.val (zero 0)
  map f := pcMap f (zero 0)
  one _ := by
    funext c
    induction c using Quotient.inductionOn with | _ => rfl
  mul f g := by
    funext c
    induction c using Quotient.inductionOn with | _ => rfl
  weak _ h := h

/-- The set comparison sends each element to its singleton component. -/
def setLeg (K : Edge sets.{u} → Prop) :
    Leg (restrict (.identity sets) K) (restrict (j.follow pi) K) where
  atObj A := cls (pointwise A) (p := zero 0)
  we A := singleton_bij A (zero 0)
  square _ _ := rfl

/-- Every simplex maps naturally to its component. -/
def spaceLeg (K : Edge spaces.{u} → Prop) :
    Leg (restrict (.identity spaces) K) (restrict (pi.follow j) K) where
  atObj X := unit X.val
  we X := unit_weak X.val
  square e _ := unit_natural e.arrow

theorem set_chain : Rezk.NaturalChain (.identity sets.{u}) (j.follow pi) :=
  .step (setLeg _)

theorem space_chain : Rezk.NaturalChain (.identity spaces.{u}) (pi.follow j) :=
  .step (spaceLeg _)

/-- Localization of sets agrees with the ordinary localization of zero-types. -/
theorem ordinary : Ordinary.Equivalence j.{u}.induced :=
  ordinary_comparison j pi (fun _ => .step (setLeg _)) space_chain.global

theorem ordinary_inverse : Ordinary.Equivalence pi.{u}.induced :=
  ordinary_comparison pi j (fun _ => .step (spaceLeg _)) set_chain.global

end WeakUnits.Tamsamani.Zero

namespace WeakUnits.Tamsamani.Zero
open WeakUnits.Ordinary WeakUnits.CutMaps WeakUnits.Rezk
universe u v w z
variable {A B E : Type u}

theorem Bij.comp {f : A → B} {g : B → E} (a : Bij f) (b : Bij g) : Bij (g ∘ f) :=
  ⟨b.1.comp a.1,b.2.comp a.2⟩

theorem Bij.cancel {f : A → B} {g : B → E} (b : Bij g) (c : Bij (g ∘ f)) : Bij f := by
  refine ⟨fun _ _ h => c.1 (congrArg g h),?_⟩
  intro y
  obtain ⟨x,h⟩ := c.2 (g y)
  exact ⟨x,b.1 h⟩

theorem sets_laws : WeakLaws sets.{u} where
  compose := by
    intro a b c f g hf hg
    exact Bij.comp (f := f) (g := g) hf hg
  cancel b c := Bij.cancel b c

theorem spaces_laws : WeakLaws spaces.{u} where
  compose := by
    intro a b c f g hf hg
    change sets.weak (pi.map (spaces.mul f g))
    rw [pi.mul]
    exact Bij.comp (f := pi.map f) (g := pi.map g) hf hg
  cancel := by
    intro a b c f g hg hfg
    change sets.weak (pi.map (spaces.mul f g)) at hfg
    rw [pi.mul] at hfg
    exact Bij.cancel hg hfg

variable {C : Ordinary.Relative.{u,v}} {D : Ordinary.Relative.{w,z}}

def graphComparison {F : RelFun C C}
    (l : Leg (restrict (.identity C) (fun _ => True)) (restrict F (fun _ => True)))
    {J K : Thin} (A : Grid C J K) : Transformation A.val (send F A).val where
  atPos s i := l.atObj (A.val.atPos s i)
  weak _ _ := l.we _
  natural h t := l.square ⟨_,_,A.val.act h t⟩ trivial

theorem spans (F : RelFun C D) (Q : RelFun D C)
    (h : Leg (restrict (.identity C) (fun _ => True)) (restrict (F.follow Q) (fun _ => True)))
    (weakId : ∀ x, C.weak (C.one x)) (J K : Thin) : Spans F Q J K := by
  intro A
  refine ⟨A.val,⟨⟨fun _ _ => C.one _,fun _ _ => weakId _,?_⟩⟩,⟨graphComparison h A⟩⟩
  intro s t i k e d
  exact (C.right _).trans (C.left _).symm

theorem set_spans (J K : Thin) : Spans j.{u} pi J K :=
  spans _ _ (setLeg _) (fun _ => ⟨fun _ _ h => h,fun y => ⟨y,rfl⟩⟩) _ _

theorem space_spans (J K : Thin) : Spans pi.{u} j J K :=
  spans _ _ (spaceLeg _) (fun x => by
    change sets.weak (pi.map (spaces.one x))
    rw [pi.one]
    exact ⟨fun _ _ h => h,fun y => ⟨y,rfl⟩⟩) _ _

/-- Bijections on every diagram test for both relative functors. -/
theorem tests (J : Thin) (k : Nat) :
    Bij (induced j.{u} J (Nerve.ordinal k)) ∧ Bij (induced pi.{u} J (Nerve.ordinal k)) :=
  ⟨all_tests j pi sets_laws (fun _ _ => set_spans _ _) space_chain J k,
    all_tests pi j spaces_laws (fun _ _ => space_spans _ _) set_chain J k⟩

theorem components (k : Nat) :
    Bij (pcMap (nerveMap j.{u}) (level k)) ∧ Bij (pcMap (nerveMap pi.{u}) (level k)) :=
  ⟨components_bijective j pi sets_laws spaces_laws (set_spans _ _) space_chain,
    components_bijective pi j spaces_laws sets_laws (space_spans _ _) set_chain⟩

end WeakUnits.Tamsamani.Zero

namespace WeakUnits.Tamsamani.Zero
open WeakUnits.Ordinary WeakUnits.CutMaps WeakUnits.Rezk
universe u v
variable {C : Ordinary.Relative.{u,v}} {F : RelFun C C}

/-- The object at an end of a natural transformation. -/
def corner (F : RelFun C C) (x : C.Obj) : Bool → C.Obj
  | false => x
  | true => F.obj x

variable (L : Leg (restrict (.identity C) (fun _ => True)) (restrict F (fun _ => True)))

/-- Action of the comparison on the product with the vertical interval. -/
def along {x y : C.Obj} (f : C.Hom x y) :
    ∀ (a b : Bool), (a = true → b = true) → C.Hom (corner F x a) (corner F y b)
  | false,false,_ => f
  | false,true,_ => C.mul f (L.atObj y)
  | true,false,bad => False.elim (Bool.false_ne_true (bad rfl))
  | true,true,_ => F.map f

theorem along_id (x : C.Obj) (a : Bool) : along L (C.one x) a a id = C.one _ := by
  cases a
  · rfl
  · exact F.one x

theorem along_mul {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z) (a b c : Bool)
    (d : a = true → b = true) (e : b = true → c = true) :
    C.mul (along L f a b d) (along L g b c e) = along L (C.mul f g) a c (fun h => e (d h)) := by
  cases a <;> cases b <;> cases c <;> try solve | simp at d e
  · rfl
  · exact (C.assoc _ _ _).symm
  · have h : C.mul g (L.atObj z) = C.mul (L.atObj y) (F.map g) :=
      L.square ⟨y,z,g⟩ trivial
    exact (C.assoc f (L.atObj y) (F.map g)).trans
      ((congrArg (fun t => C.mul f t) h.symm).trans (C.assoc _ _ _).symm)
  · exact (F.mul f g).symm

theorem along_weak (laws : WeakLaws C) {x y} (f : C.Hom x y) (w : C.weak f)
    (a b : Bool) (d : a = true → b = true) : C.weak (along L f a b d) := by
  cases a <;> cases b
  · exact w
  · exact laws.compose w (L.we _)
  · contradiction
  · exact F.weak f w

def sweep (laws : WeakLaws C) {J K : Thin} (A : Grid C J K)
    (t : Map J Nerve.interval) : Grid C J K :=
  ⟨{ atPos := fun x i => corner F (A.val.atPos x i) (t.app x)
     act := fun h k => along L (A.val.act h k) _ _ (t.mono h)
     unit := fun x i => by rw [A.val.unit]; exact along_id _ _ _
     law := by
       intro x y z i j k f g a b
       exact (along_mul L (A.val.act f a) (A.val.act g b) _ _ _ (t.mono f) (t.mono g)).trans
         (congrArg (fun d => along L d _ _ (t.mono (J.trans f g))) (A.val.law f g a b)) },
   fun h i => along_weak L laws _ (A.property h i) _ _ (t.mono h)⟩

/-- A single bisimplicial map, natural simultaneously in all string
lengths and in every simplicial operator of the space coordinate. -/
def prismMap (laws : WeakLaws C) : Hom (Transfer.cylinder (nerve C)) (nerve C) where
  app x := sweep L laws x.2 (thenMap (ordinalMap x.1) time)
  nat _ _ _ := rfl

/-- Explicit endpoints of the vertical simplicial homotopy. -/
structure Deformation {X : Space.{u} 1} (g : Hom X X) where
  functor : Hom (Transfer.cylinder X) X
  start : ∀ {p k} (x : X.pt p k),
    functor.app (p := p) (k := k) ((Delta.drop k).comp (Delta.point 0),x) = x
  finish : ∀ {p k} (x : X.pt p k),
    functor.app (p := p) (k := k) ((Delta.drop k).comp (Delta.point 1),x) = g.app x

def deform (laws : WeakLaws C) : Deformation (nerveMap F) :=
  ⟨prismMap L laws,fun _ => rfl,fun _ => rfl⟩

/-- Both composites of the two actual relative nerve maps are
homotopic to identity, even before passing to components. -/
theorem nerve_equivalence :
    Nonempty (Deformation ((nerveMap j.{u}).comp (nerveMap pi))) ∧
    Nonempty (Deformation ((nerveMap pi.{u}).comp (nerveMap j))) :=
  ⟨⟨deform (setLeg _) sets_laws⟩,⟨deform (spaceLeg _) spaces_laws⟩⟩

end WeakUnits.Tamsamani.Zero

namespace WeakUnits.Tamsamani.Zero
open WeakUnits.Ordinary
universe u

/-- A bijection has an inverse in the category of sets before localization. -/
noncomputable def inverse {A B : sets.{u}.Obj} (f : sets.Hom A B) (w : sets.weak f) :
    sets.Hom B A := fun b => Classical.choose (w.2 b)

theorem inverse_mul {A B : sets.{u}.Obj} (f : sets.Hom A B) (w : sets.weak f) :
    sets.mul (inverse f w) f = sets.one B :=
  funext fun b => Classical.choose_spec (w.2 b)

theorem mul_inverse {A B : sets.{u}.Obj} (f : sets.Hom A B) (w : sets.weak f) :
    sets.mul f (inverse f w) = sets.one A :=
  funext fun a => w.1 (Classical.choose_spec (w.2 (f a)))

/-- Evaluating localized words between sets in the original category. -/
noncomputable def evaluate : Fun sets.{u}.loc sets.toCategory :=
  Relative.lift (C := sets) (RelFun.identity sets).toFun
    ⟨inverse,mul_inverse,inverse_mul⟩

theorem embed_inverse {A B : sets.{u}.Obj} (f : sets.Hom A B) (w : sets.weak f) :
    (sets.invert f w).inv = sets.embed.map (inverse f w) := by
  apply (sets.invert f w).cancel
  exact (sets.invert f w).counit.trans
    ((sets.embed.one B).symm.trans
      ((congrArg (fun x => sets.embed.map x) (inverse_mul f w).symm).trans
        (sets.embed.mul _ _)))

theorem reduce_word {A B : sets.{u}.Obj} (z : sets.loc.Hom A B) :
    sets.embed.map (evaluate.map z) = z := by
  induction z using Quotient.inductionOn with | _ p =>
  induction p with
  | arrow f => rfl
  | undo f w => exact (embed_inverse f w).symm
  | join s t hs ht =>
    let a := Quotient.mk (sets.equations _ _) s
    let b := Quotient.mk (sets.equations _ _) t
    exact (congrArg (fun x => sets.embed.map x) (evaluate.mul a b)).trans
      ((sets.embed.mul _ _).trans (congr (congrArg (@sets.loc.mul _ _ _) hs) ht))

theorem evaluate_equivalence : Ordinary.Equivalence evaluate.{u} := by
  constructor
  · intro a b
    exact ⟨fun f g h => (reduce_word f).symm.trans
      ((congrArg (fun x => sets.embed.map x) h).trans (reduce_word g)),
      fun f => ⟨sets.embed.map f,rfl⟩⟩
  · exact fun x => ⟨x,⟨.refl _⟩⟩

/-- π₀ on the ordinary localization of zero-types, valued in sets. -/
noncomputable def componentsFunctor : Fun spaces.{u}.loc sets.toCategory where
  obj := pi.obj
  map f := evaluate.map (pi.induced.map f)
  one x := (congrArg (fun z => evaluate.map z) (pi.induced.one x)).trans (evaluate.one _)
  mul f g := (congrArg (fun z => evaluate.map z) (pi.induced.mul f g)).trans (evaluate.mul _ _)

theorem localization_to_sets : Ordinary.Equivalence componentsFunctor.{u} := by
  constructor
  · intro a b
    obtain ⟨i,s⟩ := ordinary_inverse.1 a b
    obtain ⟨j,t⟩ := evaluate_equivalence.1 (pi.obj a) (pi.obj b)
    exact ⟨j.comp i,t.comp s⟩
  · intro y
    obtain ⟨x,⟨e⟩⟩ := ordinary_inverse.2 y
    exact ⟨x,⟨e.map evaluate⟩⟩

end WeakUnits.Tamsamani.Zero
