module
public import WeakUnits.CoherentMaps

@[expose] public section

/-!
# Equivalences on the ordinary truncations

A strict map sends each prescribed boundary to an actual boundary.
In the two layers above it the test for ordinary equivalence is a test
on representatives. Arrows need only lift up to the higher relation.
Even preservation of identity classes follows from this lifting
property on endomorphisms and preservation of the higher relation.
-/

namespace WeakUnits.Cells
open WeakUnits.Ordinary
universe u

namespace Step
open StrictMap

variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {X : Layer S} {X' : Layer T} (p : Step f X X')

/-- Preservation of the relation on each parallel family. -/
def Respects (L : Parallel X) (M : Parallel X') : Prop :=
  ∀ a x y, L a x y → M _ (p.val a x) (p.val a y)

/-- Every cell with prescribed image boundary lifts modulo the target relation. -/
def OntoMod (M : Parallel X') : Prop :=
  ∀ a (y : X'.X (f.map a)), ∃ x, M _ (p.val a x) y

variable {Y : Layer X.next} {Y' : Layer X'.next} (q : Step p.next Y Y')
    {i : Fin directions} {h : i.val = d} {R : Parallel Y} {R' : Parallel Y'}

/-- The arrow map uses the actual pair of endpoints. -/
def onHom {a} {x y : X.X a} (s : Hom Y x y) : Hom Y' (p.val a x) (p.val a y) :=
  q.val _ s

theorem onHom_times {a} {x y z : X.X a} (s : Hom Y x y) (t : Hom Y y z) :
    p.onHom q (times Y i h s t) = times Y' i h (p.onHom q s) (p.onHom q t) :=
  q.mult (.top h x y z) s t

theorem respects_adjacent (un : Keeps p q i h R R') :
    p.Respects (Adjacent Y i h R) (Adjacent Y' i h R') := by
  rintro a x y ⟨s,t,l,r⟩
  refine ⟨p.onHom q s,p.onHom q t,?_,?_⟩
  · rw [← onHom_times]; exact un a x _ l
  · rw [← onHom_times]; exact un a y _ r

variable (I : Input Y i h R) (J : Input Y' i h R') (res : q.Respects R R')
    (un : Keeps p q i h R R')

include J res in
/-- To check unitality, it suffices to lift one identity class at each
image object. No surjectivity on objects is involved. -/
theorem sendsUnits_of_lift
    (lift : ∀ a (x : X.X a), ∃ s : Hom Y x x, Acts Y' i h R' (p.onHom q s)) :
    Keeps p q i h R R' := by
  intro a x e he
  obtain ⟨s,hs⟩ := lift a x
  have ls : R' _ (times Y' i h (p.onHom q e) (p.onHom q s)) (p.onHom q s) := by
    rw [← onHom_times]
    exact res _ _ _ (he.1 _ s)
  apply (J.acts_iff _).mpr
  refine Eq.trans ?_ ((J.acts_iff _).mp hs)
  exact Quotient.sound ((J.congr.eqv _).trans ((J.congr.eqv _).symm
    (hs.2 _ (p.onHom q e))) ls)

include J res in
theorem sendsUnits_of_onto (onto : q.OntoMod R') : Keeps p q i h R R' := by
  apply p.sendsUnits_of_lift q J res
  intro a x
  obtain ⟨s,hs⟩ := onto ⟨a,x,x⟩ (J.chosen (p.val a x))
  exact ⟨s,(J.acts_iff _).mpr (Quotient.sound hs)⟩

/-- The induced map on classes over a pair of parallel objects. -/
def onClasses {a} (x y : X.X a) :
    Quotient (I.classes x y) → Quotient (J.classes (p.val a x) (p.val a y)) :=
  Quotient.lift (fun s => Quotient.mk _ (p.onHom q s))
    (fun _ _ hs => Quotient.sound (res _ _ _ hs))

/-- The functor between ordinary truncations for a fixed boundary. -/
noncomputable def truncation (a : B) : Fun (I.trunc a) (J.trunc (f.map a)) where
  obj := p.val a
  map := p.onClasses q I J res _ _
  one x := (J.acts_iff _).mp (un a x _ (I.acts x))
  mul := by
    intro x y z s t
    induction s using Quotient.inductionOn with | _ s =>
    induction t using Quotient.inductionOn with | _ t =>
    exact congrArg (Quotient.mk (J.classes (p.val a x) (p.val a z)))
      (p.onHom_times q s t)

/-- Exactly the arrow test in a single truncation. In particular fullness
means surjectivity on classes, not on the representatives. -/
theorem fullyFaithful_iff (a : B) :
    FullyFaithful (p.truncation q I J res un a) ↔
    ∀ x y : X.X a, OnFibre (p.onHom q (x := x) (y := y)) (R _) (R' _) := by
  constructor
  · intro ff x y
    refine ⟨fun s t => ⟨res _ _ _,fun e => ?_⟩,?_⟩
    · apply Quotient.exact (s := I.classes x y)
      apply (ff x y).1
      exact Quotient.sound e
    · intro t
      obtain ⟨v,hv⟩ := (ff x y).2 (Quotient.mk (J.classes _ _) t)
      obtain ⟨s,rfl⟩ := Quotient.exists_rep (s := I.classes x y) v
      exact ⟨s,Quotient.exact hv⟩
  · intro arrow x y
    constructor
    · intro u v
      induction u using Quotient.inductionOn with | _ s =>
      induction v using Quotient.inductionOn with | _ t =>
      intro e
      exact Quotient.sound (((arrow x y).detects s t).mpr (Quotient.exact e))
    · intro v
      obtain ⟨t,rfl⟩ := Quotient.exists_rep (s := J.classes (p.val a x) (p.val a y)) v
      obtain ⟨s,hs⟩ := (arrow x y).onto t
      exact ⟨Quotient.mk (I.classes x y) s,Quotient.sound hs⟩

/-- Essential surjectivity at one boundary requires only the lower relation. -/
theorem essentiallySurjective_iff (a : B) :
    EssentiallySurjective (p.truncation q I J res un a) ↔
    ∀ y : X'.X (f.map a), ∃ x, Adjacent Y' i h R' _ (p.val a x) y := by
  constructor
  · intro es y
    obtain ⟨x,⟨e⟩⟩ := es y
    exact ⟨x,(J.iso_iff _ _).mpr ⟨e.symm⟩⟩
  · intro onto y
    obtain ⟨x,hx⟩ := onto y
    obtain ⟨e⟩ := (J.iso_iff _ _).mp hx
    exact ⟨x,⟨e.symm⟩⟩

/-- Representative criterion for an equivalence, at a single boundary. -/
theorem truncation_iff (a : B) :
    Ordinary.Equivalence (p.truncation q I J res un a) ↔
    (∀ x y : X.X a, OnFibre (p.onHom q (x := x) (y := y)) (R _) (R' _)) ∧
    (∀ y : X'.X (f.map a), ∃ x, Adjacent Y' i h R' _ (p.val a x) y) :=
  and_congr (p.fullyFaithful_iff q I J res un a)
    (p.essentiallySurjective_iff q I J res un a)

/-- Fully faithful maps reflect the lower relation by lifting both
directions of an isomorphism of classes. -/
theorem detects_adjacent (a : B) (ff : FullyFaithful (p.truncation q I J res un a))
    (x y : X.X a) :
    Adjacent Y i h R a x y ↔ Adjacent Y' i h R' _ (p.val a x) (p.val a y) := by
  refine ⟨p.respects_adjacent q un a x y,fun e => ?_⟩
  let F := p.truncation q I J res un a
  obtain ⟨k⟩ := (J.iso_iff _ _).mp e
  obtain ⟨s,hs⟩ := (ff x y).2 k.to
  obtain ⟨t,ht⟩ := (ff y x).2 k.inv
  refine (I.iso_iff _ _).mpr ⟨⟨s,t,(ff x x).1 ?_,(ff y y).1 ?_⟩⟩
  · erw [F.mul,F.one,hs,ht]; exact k.unit
  · erw [F.mul,F.one,hs,ht]; exact k.counit

/-- Over all boundaries, ordinary equivalences are equivalent to
bijections on classes in both consecutive layers. -/
theorem all_iff :
    (∀ a, Ordinary.Equivalence (p.truncation q I J res un a)) ↔
    (∀ b, OnFibre (q.val b) (R b) (R' _)) ∧
    (∀ a, OnFibre (p.val a) (Adjacent Y i h R a) (Adjacent Y' i h R' _)) := by
  constructor
  · intro eqv
    refine ⟨fun b => ?_,fun a => ⟨p.detects_adjacent q I J res un a (eqv a).1,?_⟩⟩
    · exact ((p.truncation_iff q I J res un b.wall).mp (eqv b.wall)).1 b.src b.tgt
    · exact ((p.truncation_iff q I J res un a).mp (eqv a)).2
  · rintro ⟨top,low⟩ a
    exact (p.truncation_iff q I J res un a).mpr
      ⟨fun x y => top ⟨a,x,y⟩,(low a).onto⟩

include I J in
/-- A step of downward induction. Once the maps of the higher fibres
are bijective on classes, only surjectivity on lower classes remains. -/
theorem descend (upper : ∀ b, OnFibre (q.val b) (R b) (R' _))
    (onto : p.OntoMod (Adjacent Y' i h R')) :
    ∀ a, OnFibre (p.val a) (Adjacent Y i h R a) (Adjacent Y' i h R' _) := by
  have r : q.Respects R R' := fun b x y => ((upper b).detects x y).mp
  have u := p.sendsUnits_of_onto q J r (fun b => (upper b).onto)
  intro a
  have ff := (p.fullyFaithful_iff q I J r u a).mpr (fun x y => upper ⟨a,x,y⟩)
  exact ⟨p.detects_adjacent q I J r u a ff,onto a⟩

end Step

namespace StrictMap
variable {A B : Four.{u}} {f : StrictMap A B}

/-- The recursive surjectivity test. Only at the top dimension is
injectivity required explicitly. -/
structure LocalTest (f : StrictMap A B) : Prop where
  obj : ∀ y, ∃ x, rel0 B (f.obj x) y
  one : f.one.OntoMod B.rel1
  two : f.two.OntoMod B.rel2
  three : f.three.OntoMod B.rel3
  four : ∀ a, Function.Injective (f.four.val a) ∧ Function.Surjective (f.four.val a)

theorem Weak.test (w : Weak f) : LocalTest f :=
  ⟨w.obj.onto,fun a => (w.one a).onto,fun a => (w.two a).onto,
    fun a => (w.three a).onto,w.four⟩

theorem top_iff : (∀ a, OnFibre (f.four.val a) (A.equal4 a) (B.equal4 _)) ↔
    ∀ a, Function.Injective (f.four.val a) ∧ Function.Surjective (f.four.val a) :=
  ⟨fun w a => ⟨fun {_ _} => ((w a).detects _ _).mpr,(w a).onto⟩,
   fun w a => ⟨fun _ _ => ⟨congrArg (f.four.val a),fun h => (w a).1 h⟩,(w a).2⟩⟩

/-- Reflection at all lower levels is a consequence of the top
bijection and the local surjectivities. -/
theorem weak_iff_test (c : Coherent A) (d : Coherent B) :
    Weak f ↔ LocalTest f := by
  refine ⟨Weak.test, fun t => ?_⟩
  have three := f.three.descend f.four c.top d.top (top_iff.mpr t.four) t.three
  have two := f.two.descend f.three c.three d.three three t.two
  have one := f.one.descend f.two c.two d.two two t.one
  have obj := (onObjects f.obj).descend f.one c.one d.one one (fun _ => t.obj)
  exact ⟨obj PUnit.unit,one,two,three,t.four⟩

/-- No separate unitality test is needed on a weak map to a coherent target. -/
theorem Weak.unital (w : Weak f) (d : Coherent B) : Unital f :=
  ⟨(onObjects f.obj).sendsUnits_of_onto f.one d.one
     (fun a x y => ((w.one a).detects x y).mp) w.test.one,
   f.one.sendsUnits_of_onto f.two d.two
     (fun a x y => ((w.two a).detects x y).mp) w.test.two,
   f.two.sendsUnits_of_onto f.three d.three
     (fun a x y => ((w.three a).detects x y).mp) w.test.three,
   f.three.sendsUnits_of_onto f.four d.top
     (fun a _ _ => congrArg (f.four.val a)) (fun a => (w.four a).2)⟩

namespace Unital
variable (u : Unital f) (c : Coherent A) (d : Coherent B)

include u in
theorem respects_one : f.one.Respects A.rel1 B.rel1 :=
  f.one.respects_adjacent f.two u.two

include u in
theorem respects_two : f.two.Respects A.rel2 B.rel2 :=
  f.two.respects_adjacent f.three u.three

include u in
theorem respects_three : f.three.Respects A.rel3 B.rel3 :=
  f.three.respects_adjacent f.four u.four

/-- Ordinary functor on the object truncation. -/
noncomputable def outer :=
  (onObjects f.obj).truncation f.one c.one d.one u.respects_one u.one PUnit.unit

/-- Ordinary functor on each one-cell truncation. -/
noncomputable def first (a) :=
  f.one.truncation f.two c.two d.two u.respects_two u.two a

/-- Ordinary functor on each two-cell truncation. -/
noncomputable def second (a) :=
  f.two.truncation f.three c.three d.three u.respects_three u.three a

/-- Ordinary functor on each three-cell truncation. -/
noncomputable def third (a) :=
  f.three.truncation f.four c.top d.top (fun b _ _ => congrArg (f.four.val b)) u.four a

/-- Ordinary equivalence of every truncation for a unital strict map. -/
def TruncationEquivalences : Prop :=
  Ordinary.Equivalence (u.outer c d) ∧
  (∀ a, Ordinary.Equivalence (u.first c d a)) ∧
  (∀ a, Ordinary.Equivalence (u.second c d a)) ∧
  (∀ a, Ordinary.Equivalence (u.third c d a))

/-- The four-level comparison test characterizes equivalences of all
ordinary truncations, with every boundary kept fixed in the source. -/
theorem weak_iff_truncations : Weak f ↔ u.TruncationEquivalences c d := by
  have outerTest := (onObjects f.obj).all_iff f.one c.one d.one u.respects_one u.one
  have firstTest := f.one.all_iff f.two c.two d.two u.respects_two u.two
  have secondTest := f.two.all_iff f.three c.three d.three u.respects_three u.three
  have thirdTest := f.three.all_iff f.four c.top d.top
    (fun b _ _ => congrArg (f.four.val b)) u.four
  constructor
  · intro w
    exact ⟨outerTest.mpr ⟨w.one,fun _ => w.obj⟩ PUnit.unit,firstTest.mpr ⟨w.two,w.one⟩,
      secondTest.mpr ⟨w.three,w.two⟩,thirdTest.mpr ⟨top_iff.mpr w.four,w.three⟩⟩
  · rintro ⟨e₀,e₁,e₂,e₃⟩
    have t := outerTest.mp (fun _ => e₀)
    exact ⟨t.2 PUnit.unit,t.1,(firstTest.mp e₁).1,(secondTest.mp e₂).1,
      top_iff.mp (thirdTest.mp e₃).1⟩
end Unital

/-- Unitality is automatic in the recursive test. The induced ordinary
functors therefore exist and are equivalences simultaneously. -/
theorem local_test_iff_truncations (c : Coherent A) (d : Coherent B) :
    LocalTest f ↔ ∃ u : Unital f, u.TruncationEquivalences c d := by
  rw [← weak_iff_test c d]
  exact ⟨fun w => ⟨w.unital d, ((w.unital d).weak_iff_truncations c d).mp w⟩,
    fun ⟨u,e⟩ => (u.weak_iff_truncations c d).mpr e⟩

end StrictMap
end WeakUnits.Cells
