module
public import WeakUnits.Detection
public import WeakUnits.Ordinary

@[expose] public section

/-!
# The ordinary truncations in §§7, 8 and 14

We justify the representative-level recursion by constructing the actual
categories of classes. If composition in the other directions preserves
the identity classes, isomorphism in a truncation is again a congruence.
Consequently this construction can be iterated down through all four
levels. No geometric completion is used here.
-/
namespace WeakUnits.Cells
open WeakUnits.Ordinary
universe u
variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}

structure Congruent {A : Layer S} (R : Parallel A) : Prop where
  eqv : ∀ a, _root_.Equivalence (R a)
  op : ∀ {i a b c} (p : S.P i a b c) {x x' y y'},
    R a x x' → R b y y' → R c (A.op p x y) (A.op p x' y')

variable {X : Layer S} {Y : Layer X.next} {i : Fin directions} {h : i.val = d} {R : Parallel Y}

/-- The nonunital composition functors carry pairs of inner identity
classes to identity classes. The two incoming boundaries need not agree. -/
def CompatibleUnits (Y : Layer X.next) (i : Fin directions) (h : i.val = d) (R : Parallel Y) : Prop :=
  ∀ {j a b c} (p : S.P j a b c) (x : X.X a) (y : X.X b)
    (e : Hom Y x x) (f : Hom Y y y), Acts Y i h R e → Acts Y i h R f →
      Acts Y i h R (x := X.op p x y) (Y.op (.low p x x y y) e f)

structure Input (Y : Layer X.next) (i : Fin directions) (h : i.val = d) (R : Parallel Y) : Prop where
  congr : Congruent R
  units : HasUnits Y i h R
  paired : CompatibleUnits Y i h R

namespace Input
variable (I : Input Y i h R) {a : B} {x y z : X.X a}

include I in
theorem times_congr {f f' : Hom Y x y} {g g' : Hom Y y z}
    (e : R _ f f') (e' : R _ g g') :
    R _ (times Y i h f g) (times Y i h f' g') := I.congr.op _ e e'

def classes (I : Input Y i h R) (x y : X.X a) : Setoid (Hom Y x y) :=
  ⟨R _,I.congr.eqv _⟩

noncomputable def chosen (I : Input Y i h R) (x : X.X a) : Hom Y x x :=
  Classical.choose (I.units a x)

theorem acts (x : X.X a) : Acts Y i h R (I.chosen x) :=
  Classical.choose_spec (I.units a x)

noncomputable def trunc (I : Input Y i h R) (a : B) : Category where
  Obj := X.X a
  Hom x y := Quotient (I.classes x y)
  one x := Quotient.mk _ (I.chosen x)
  mul := Quotient.lift₂ (fun f g => Quotient.mk _ (times Y i h f g))
    (fun _ _ _ _ p q => Quotient.sound (I.times_congr p q))
  left f := Quotient.inductionOn f fun _ => Quotient.sound ((I.acts _).1 _ _)
  right f := Quotient.inductionOn f fun _ => Quotient.sound ((I.acts _).2 _ _)
  assoc := by
    intro a b c d x y z
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    induction z using Quotient.inductionOn with | _ z =>
    exact congrArg (Quotient.mk (I.classes _ _))
      (Y.laws.1 (.top h a b c) (.top h a c d) (.top h b c d) (.top h a b d) x y z)

theorem acts_iff (e : Hom Y x x) :
    Acts Y i h R e ↔ Quotient.mk (I.classes x x) e = (I.trunc a).one x := by
  constructor
  · intro u
    exact Quotient.sound ((I.congr.eqv _).trans
      ((I.congr.eqv _).symm ((I.acts x).2 x e)) (u.1 _ (I.chosen x)))
  · intro hu
    have same : R _ e (I.chosen x) := Quotient.exact hu
    constructor
    · intro y g
      exact (I.congr.eqv _).trans (I.times_congr same ((I.congr.eqv _).refl g))
        ((I.acts x).1 y g)
    · intro y g
      exact (I.congr.eqv _).trans (I.times_congr ((I.congr.eqv _).refl g) same)
        ((I.acts x).2 y g)

theorem iso_iff (x y : X.X a) :
    Adjacent Y i h R a x y ↔ Nonempty (Iso (I.trunc a) x y) := by
  constructor
  · rintro ⟨f,g,p,q⟩
    exact ⟨⟨Quotient.mk (I.classes x y) f, Quotient.mk (I.classes y x) g,
      (I.acts_iff _).mp p,(I.acts_iff _).mp q⟩⟩
  · rintro ⟨⟨f,g,l,r⟩⟩
    obtain ⟨f,rfl⟩ := Quotient.exists_rep (s := I.classes x y) f
    obtain ⟨g,rfl⟩ := Quotient.exists_rep (s := I.classes y x) g
    exact ⟨f,g,(I.acts_iff _).mpr l,(I.acts_iff _).mpr r⟩

include I in
theorem lower : Congruent (Adjacent Y i h R) := by
  constructor
  · intro a
    constructor
    · exact fun x => (I.iso_iff x x).mpr ⟨Iso.refl (C := I.trunc a) x⟩
    · intro x y xy
      obtain ⟨p⟩ := (I.iso_iff x y).mp xy
      exact (I.iso_iff y x).mpr ⟨p.symm⟩
    · intro x y z xy yz
      obtain ⟨p⟩ := (I.iso_iff x y).mp xy
      obtain ⟨q⟩ := (I.iso_iff y z).mp yz
      exact (I.iso_iff x z).mpr ⟨p.trans q⟩
  · rintro j a b c p x x' y y' ⟨f,g,l,r⟩ ⟨u,v,m,n⟩
    have ji : j < i := Nat.lt_of_lt_of_eq (S.below p) h.symm
    have exch {x x' : X.X a} {y y' : X.X b} (f : Hom Y x x') (g : Hom Y x' x)
        (u : Hom Y y y') (v : Hom Y y' y) :
        times Y i h (Y.op (.low p x x' y y') f u) (Y.op (.low p x' x y' y) g v) =
        Y.op (.low p x x y y) (times Y i h f g) (times Y i h u v) :=
      (Y.laws.2 ji (.top h x x' x) (.top h y y' y) (.low p x x y y)
        (.low p x x' y y') (.low p x' x y' y) (.top h _ _ _) f g u v).symm
    refine ⟨Y.op (.low p x x' y y') f u,Y.op (.low p x' x y' y) g v,?_,?_⟩
    · rw [exch]; exact I.paired p _ _ _ _ l m
    · rw [exch]; exact I.paired p _ _ _ _ r n
end Input


namespace FaceMap.Cover
variable {f : FaceMap S T} {U : Layer T} (p : f.Cover U)

theorem congruence {L : Parallel p.src} {M : Parallel U} (e : p.Detects L M)
    (m : Congruent M) : Congruent L := by
  constructor
  · intro a
    exact ⟨fun x => (e _ _ _).mpr ((m.eqv _).refl _),
      fun h => (e _ _ _).mpr ((m.eqv _).symm ((e _ _ _).mp h)),
      fun h k => (e _ _ _).mpr ((m.eqv _).trans ((e _ _ _).mp h) ((e _ _ _).mp k))⟩
  · intro j a b c w x x' y y' u v
    apply (e _ _ _).mpr
    rw [p.mult w x y,p.mult w x' y']
    exact m.op (f.joint w) ((e _ _ _).mp u) ((e _ _ _).mp v)

variable {V : Layer U.next} (q : p.next.Cover V)
    {L : Parallel q.src} {M : Parallel V} (e : q.Detects L M) (I : Input V i h M)

include e I in
theorem pull : Input q.src i h L := by
  refine ⟨q.congruence e I.congr,lift_units i h p q e I.units,?_⟩
  intro j a b c w x y u v l r
  apply (acts i h p q e _ _).mpr
  have low :
      send p q (q.src.op (.low w x x y y) u v) =
        V.op (p.next.joint (.low w x x y y)) (send p q u) (send p q v) :=
    q.mult _ _ _
  rw [low]
  have l' := (acts i h p q e x u).mp l
  have r' := (acts i h p q e y v).mp r
  have eq := p.mult w x y
  change p.val c (p.src.op w x y) = U.op (f.joint w) (p.val a x) (p.val b y) at eq
  have aux (z : U.X (f.map c))
      (joint : U.next.P j ⟨f.map a,p.val a x,p.val a x⟩
        ⟨f.map b,p.val b y,p.val b y⟩ ⟨f.map c,z,z⟩)
      (hz : z = U.op (f.joint w) (p.val a x) (p.val b y)) :
      Acts V i h M (x := z) (V.op joint (send p q u) (send p q v)) := by
    subst z
    exact I.paired (f.joint w) _ _ _ _ l' r'
  exact aux _ (p.next.joint (.low w x x y y)) eq

/-- Map the classes in a fixed lower fibre. Each quotient is taken over
its own pair of endpoints. -/
def mapHom {a} (x y : p.src.X a) :
    Quotient ((pull p q e I).classes x y) → Quotient (I.classes (p.val _ x) (p.val _ y)) :=
  Quotient.lift (fun t => Quotient.mk _ (send p q t))
    (fun _ _ same => Quotient.sound ((e _ _ _).mp same))

noncomputable def truncate (a) : Fun ((pull p q e I).trunc a) (I.trunc (f.map a)) where
  obj := p.val a
  map := mapHom p q e I _ _
  one x := (I.acts_iff _).mp ((acts i h p q e x _).mp ((pull p q e I).acts x))
  mul := by
    intro x y z u v
    induction u using Quotient.inductionOn with | _ u =>
    induction v using Quotient.inductionOn with | _ v =>
    exact congrArg (Quotient.mk (I.classes (p.val _ x) (p.val _ z))) (send_times i h p q u v)

theorem truncation_equivalence (a) : Ordinary.Equivalence (truncate p q e I a) := by
  constructor
  · intro x y
    constructor
    · intro u v
      induction u using Quotient.inductionOn with | _ u =>
      induction v using Quotient.inductionOn with | _ v =>
      intro k
      apply Quotient.sound
      exact (e _ _ _).mpr (Quotient.exact k)
    · intro t
      obtain ⟨z,rfl⟩ := Quotient.exists_rep (s := I.classes (p.val _ x) (p.val _ y)) t
      obtain ⟨u,rfl⟩ := (onto_hom p q x y) z
      exact ⟨Quotient.mk ((pull p q e I).classes x y) u,rfl⟩
  · intro y
    obtain ⟨x,rfl⟩ := p.onto a y
    exact ⟨x,⟨Iso.refl (C := I.trunc (f.map a)) _⟩⟩

end FaceMap.Cover

/-- The only extra closure condition imposed on target identity
classes is preservation by lower-direction products. -/
structure Coherent (A : Four) : Prop where
  has : A.IdentityClasses
  inTwo : CompatibleUnits A.two 1 rfl A.rel2
  inThree : CompatibleUnits A.three 2 rfl A.rel3
  inFour : CompatibleUnits A.four 3 rfl A.equal4

namespace Coherent
variable {A : Four} (c : Coherent A)

include c in
theorem top : Input A.four 3 rfl A.equal4 :=
  ⟨⟨fun _ => ⟨fun _ => rfl,Eq.symm,Eq.trans⟩,
    by intro i a b z p x x' y y' e f; cases e; cases f; rfl⟩, c.has.2.2.2, c.inFour⟩
include c in
theorem three : Input A.three 2 rfl A.rel3 := ⟨c.top.lower,c.has.2.2.1,c.inThree⟩
include c in
theorem two : Input A.two 1 rfl A.rel2 := ⟨c.three.lower,c.has.2.1,c.inTwo⟩
include c in
theorem one : Input A.one 0 rfl A.rel1 :=
  ⟨c.two.lower,c.has.1,fun p => False.elim p⟩

open FaceMap.Cover

include c in
theorem lift (P : Resolution A) : Coherent P.source :=
  ⟨P.identity_classes c.has, (pull P.p P.q P.detects_two c.two).paired,
    (pull P.q P.r P.detects_three c.three).paired, (pull P.r P.t P.detects_four c.top).paired⟩

/-- Equivalences of categories at all four levels, for every prescribed
boundary of the resolving category. -/
theorem all_truncations (P : Resolution A) :
    (∀ a, Ordinary.Equivalence (truncate A.bottom P.p P.detects_one c.one a)) ∧
    (∀ a, Ordinary.Equivalence (truncate P.p P.q P.detects_two c.two a)) ∧
    (∀ a, Ordinary.Equivalence (truncate P.q P.r P.detects_three c.three a)) ∧
    (∀ a, Ordinary.Equivalence (truncate P.r P.t P.detects_four c.top a)) :=
  ⟨truncation_equivalence _ _ _ _,truncation_equivalence _ _ _ _,
    truncation_equivalence _ _ _ _,truncation_equivalence _ _ _ _⟩

end Coherent
end WeakUnits.Cells
