module
public import WeakUnits.Resolution

@[expose] public section

/-!
# Intrinsic truncations under a resolution

We recurse from literal equality of four-cells. At each lower level two
parallel cells are related when there are arrows in both directions whose
composites act as identities modulo the preceding relation. This explicit
recursive relation is meaningful before proving any unitality.

The comparison below uses no assumption of full faithfulness in lower
dimensions. It derives reflection and preservation from the bijection in
degree four and the surjections at every prescribed lower boundary.
Comparison of this test to equivalences of realized hom objects requires
the geometric realization theorem of the paper.
-/
namespace WeakUnits.Cells
universe u

variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}

abbrev Parallel (A : Layer S) := ∀ b, A.X b → A.X b → Prop

variable {X : Layer S} (Y : Layer X.next) (i : Fin directions) (h : i.val = d)

abbrev Hom (Y : Layer X.next) {a} (x y : X.X a) := Y.X ⟨a,x,y⟩

def times {a} {x y z : X.X a} : Hom Y x y → Hom Y y z → Hom Y x z :=
  Y.op (i := i) (Layer.Join.top h x y z)

/-- Identity action in both directions modulo a relation on parallel arrows. -/
def Acts (R : Parallel Y) {a} {x : X.X a} (e : Hom Y x x) : Prop :=
  (∀ (y : X.X a) (f : Hom Y x y), R _ (times Y i h e f) f) ∧
  (∀ (y : X.X a) (f : Hom Y y x), R _ (times Y i h f e) f)

/-- Existence of an identity class at every cell. -/
def HasUnits (R : Parallel Y) : Prop :=
  ∀ a (x : X.X a), ∃ e : Hom Y x x, Acts Y i h R e

/-- Isomorphism in the ordinary truncation, expressed on representatives. -/
def Adjacent (R : Parallel Y) : Parallel X :=
  fun _ x y => ∃ f : Hom Y x y, ∃ g : Hom Y y x,
    Acts Y i h R (times Y i h f g) ∧ Acts Y i h R (times Y i h g f)

namespace FaceMap.Cover
variable {f : FaceMap S T} {U : Layer T} (p : f.Cover U)

/-- Reflection as well as preservation at a fixed boundary. -/
def Detects (R : Parallel p.src) (R' : Parallel U) : Prop :=
  ∀ a x y, R a x y ↔ R' (f.map a) (p.val a x) (p.val a y)

variable {V : Layer U.next} (q : p.next.Cover V)
    {R : Parallel q.src} {R' : Parallel V}

/-- The higher label of a cell with its actual faces. -/
def send {a} {x y : p.src.X a} (u : Hom q.src x y) :
    Hom V (p.val a x) (p.val a y) := q.val _ u

theorem onto_hom {a} (x y : p.src.X a) :
    Function.Surjective (send p q (x := x) (y := y)) := q.onto _

theorem send_times {a} {x y z : p.src.X a} (u : Hom q.src x y) (v : Hom q.src y z) :
    send p q (times q.src i h u v) = times V i h (send p q u) (send p q v) :=
  q.mult (.top h x y z) u v

theorem acts (det : q.Detects R R') {a} (x : p.src.X a) (e : Hom q.src x x) :
    Acts q.src i h R e ↔ Acts V i h R' (send p q e) := by
  constructor
  · intro u
    constructor
    · intro y g
      obtain ⟨z,rfl⟩ := p.onto a y
      obtain ⟨v,rfl⟩ := onto_hom p q x z g
      rw [← send_times]
      exact (det _ _ _).mp (u.1 z v)
    · intro y g
      obtain ⟨z,rfl⟩ := p.onto a y
      obtain ⟨v,rfl⟩ := onto_hom p q z x g
      rw [← send_times]
      exact (det _ _ _).mp (u.2 z v)
  · intro u
    constructor
    · intro z v
      apply (det _ _ _).mpr
      have l := u.1 _ (send p q v)
      rw [← send_times] at l
      exact l
    · intro z v
      apply (det _ _ _).mpr
      have r := u.2 _ (send p q v)
      rw [← send_times] at r
      exact r

theorem descend (det : q.Detects R R') :
    p.Detects (Adjacent q.src i h R) (Adjacent V i h R') := by
  intro a x y
  constructor
  · rintro ⟨u,v,l,r⟩
    refine ⟨send p q u,send p q v,?_,?_⟩
    · rw [← send_times]; exact (acts i h p q det x _).mp l
    · rw [← send_times]; exact (acts i h p q det y _).mp r
  · rintro ⟨s,t,l,r⟩
    obtain ⟨u,rfl⟩ := onto_hom p q x y s
    obtain ⟨v,rfl⟩ := onto_hom p q y x t
    refine ⟨u,v,(acts i h p q det x _).mpr ?_,(acts i h p q det y _).mpr ?_⟩
    · rw [send_times]; exact l
    · rw [send_times]; exact r

theorem lift_units (det : q.Detects R R') (units : HasUnits V i h R') :
    HasUnits q.src i h R := by
  intro a x
  obtain ⟨e,act⟩ := units _ (p.val a x)
  obtain ⟨u,rfl⟩ := onto_hom p q x x e
  exact ⟨u,(acts i h p q det x u).mpr act⟩

end FaceMap.Cover

namespace Four
variable (A : Four)

def equal4 : Parallel A.four := fun _ => Eq
def rel3 : Parallel A.three := Adjacent A.four 3 rfl A.equal4
def rel2 : Parallel A.two := Adjacent A.three 2 rfl A.rel3
def rel1 : Parallel A.one := Adjacent A.two 1 rfl A.rel2

/-- Existence of the recursively computed identity classes in every degree. -/
def IdentityClasses : Prop :=
  HasUnits A.one 0 rfl A.rel1 ∧ HasUnits A.two 1 rfl A.rel2 ∧
  HasUnits A.three 2 rfl A.rel3 ∧ HasUnits A.four 3 rfl A.equal4

def bottom : (FaceMap.ident initial).Cover (objects A.O) :=
  (FaceMap.ident initial).finish (objects A.O)

end Four

namespace Resolution
open FaceMap.Cover
variable {A : Four} (P : Resolution A)

theorem detects_four : P.t.Detects P.source.equal4 A.equal4 :=
  fun a _ _ => ⟨congrArg (P.t.val a),fun h => P.faithful a h⟩

theorem detects_three : P.r.Detects P.source.rel3 A.rel3 :=
  descend 3 rfl P.r P.t P.detects_four

theorem detects_two : P.q.Detects P.source.rel2 A.rel2 :=
  descend 2 rfl P.q P.r P.detects_three

theorem detects_one : P.p.Detects P.source.rel1 A.rel1 :=
  descend 1 rfl P.p P.q P.detects_two

/-- In particular the outer identity test is reflected even though
several different words can have the same target label. -/
theorem outer (x : A.O) (e : P.source.one.X ⟨PUnit.unit,x,x⟩) :
    Acts P.source.one 0 rfl P.source.rel1 (x := x) e ↔
    Acts A.one 0 rfl A.rel1 (x := x) (P.p.val _ e) :=
  acts 0 rfl A.bottom P.p P.detects_one x e

theorem identity_classes (h : A.IdentityClasses) : P.source.IdentityClasses :=
  ⟨lift_units 0 rfl A.bottom P.p P.detects_one h.1,
   lift_units 1 rfl P.p P.q P.detects_two h.2.1,
   lift_units 2 rfl P.q P.r P.detects_three h.2.2.1,
   lift_units 3 rfl P.r P.t P.detects_four h.2.2.2⟩

/-- A free lower resolution of a strict target lifts identity classes
in each dimension and detects all the recursively defined relations. -/
theorem representation_on_classes (X : Four) (h : X.IdentityClasses) :
    ∃ P : Resolution X, P.source.IdentityClasses ∧
      P.p.Detects P.source.rel1 X.rel1 ∧ P.q.Detects P.source.rel2 X.rel2 ∧
      P.r.Detects P.source.rel3 X.rel3 ∧ P.t.Detects P.source.equal4 X.equal4 :=
  ⟨resolve X,(resolve X).identity_classes h,(resolve X).detects_one,(resolve X).detects_two,
    (resolve X).detects_three,(resolve X).detects_four⟩

end Resolution
end WeakUnits.Cells
