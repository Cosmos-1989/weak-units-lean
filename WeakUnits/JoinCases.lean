module
public import WeakUnits.JoinTransfer

@[expose] public section

/-!
# The two subdivision cases

A comparable pair of events contracts the punctured flag fibre. In
the discrete case, the base may already be a punctured total category
from the preceding dimension. We pass through the comparison cylinder
twice. This step cannot assume that weak contractibility of the preceding
total category yields an order contraction on its vertices.
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps WeakUnits.CutMaps.Nerve WeakUnits.Relative
open WeakUnits.Relative.Terminal
open WeakUnits.Subdivision (identity)
variable {A B C D : Thin}

theorem conical_dominated (i : Map A B) (r : Map B A)
    (h : Zigzag (identity A) (thenMap i r)) (s : Conical B) : Conical A := by
  intro X K V kan a
  have rim_r (x) : rim B x → rim A ((cn r).app x) := by
    intro e
    cases x <;> exact e
  let label : Label (rim B) V K :=
    ⟨fun u z e => a.val (thenMap u (cn r)) z (e.imp (fun p j => rim_r _ (p j)) id),
      fun t _ _ _ => a.nat t _ _ _⟩
  obtain ⟨w,hw⟩ := s kan label
  have eq : cn (thenMap i r) = thenMap (cn i) (cn r) :=
    map_eq fun x => by cases x <;> rfl
  have run : Runs a (cn (thenMap i r)) := by
    rw [eq]
    refine ⟨⟨fun u z _ => w.val (thenMap u (cn i)) z (.inl fun _ => trivial),
      fun t _ _ _ => w.nat t _ _ _⟩,?_⟩
    intro n u x p d
    have e : Domain (rim B) V (thenMap u (cn i)) x := by
      refine d.imp (fun q j => ?_) id
      have hj := q j
      change rim B ((cn i).app (u.app j))
      cases t : (u.app j : Option A.Obj) <;> rw [t] at hj <;> exact hj
    exact (hw _ x e (.inl fun _ => trivial)).symm
  have r₀ := (cn_preserve kan a h).mpr run
  have e : cn (identity A) = identity (cone A) := map_eq fun x => by cases x <;> rfl
  rw [e] at r₀
  obtain ⟨g,hg⟩ := r₀
  exact ⟨g,fun u x p _ => (hg u x p p).symm⟩

theorem conical_retract (i : Map A B) (r : Map B A)
    (h : ∀ a, r.app (i.app a) = a) (s : Conical B) : Conical A :=
  conical_dominated i r (.up (fun a => by
    change A.le a (r.app (i.app a))
    rw [h]
    exact A.refl _)) s

theorem terminal (x : A.Obj) (h : ∀ y, A.le y x) : Contracts A :=
  ⟨x,.up h⟩

theorem initial (x : A.Obj) (h : ∀ y, A.le x y) : Contracts A :=
  ⟨x,.reverse (.up h)⟩

/-- Comparable events contract flags by a sequence of rank changes. -/
theorem comparable {E : Type} {R : E → E → Prop}
    (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (finite : ∃ s : List E, ∀ x, x ∈ s) (pair : ∃ x y, R x y) :
    Contracts (flags (Subdivision.ideals R)) := by
  classical
  obtain ⟨s,full⟩ := finite
  obtain ⟨t,all,ext⟩ := Subdivision.extension R irr tr s full
  obtain ⟨p,f,hp,bounds,mono⟩ := Orders.ideal_contraction R irr tr t all ext pair
  let v : (Subdivision.ideals R).Obj := ⟨p,hp⟩
  let m : Map (Subdivision.ideals R) (Subdivision.ideals R) :=
    ⟨fun a => ⟨f a.val,(bounds _ a.property).1⟩,fun h => mono _ _ h⟩
  have l : Below (identity (Subdivision.ideals R)) m := fun a => (bounds _ a.property).2.1
  have r : Below (constant (Subdivision.ideals R) v) m := fun a => (bounds _ a.property).2.2
  have z := (subdivide (Subdivision.bySize R s full) l).join
    (subdivide (Subdivision.bySize R s full) r).reverse
  rw [Subdivision.flags_identity, flags_constant] at z
  exact ⟨CutMaps.vertex v,z⟩

/-- Proper horizontal cuts of a list with at least two symbols. -/
def horizontal (n : Nat) := sub (subdivisions n) (punctured n)

theorem horizontal_contract (n : Nat) : Contracts (horizontal n) :=
  terminal (A := horizontal n) ⟨fun _ => True,⟨0,trivial⟩⟩ (fun _ _ _ => trivial)

namespace Diagram
open Pt
variable (F : Diagram A B)

theorem of_join (ord : FiniteOrder B) (h : Conical (sum A B)) : Conical F.groth :=
  from_acyclic (F.old (fun _ => False))
    (conical_dominated F.project F.roof (.up F.deformation) h)
    (fun kan a => F.extend ord kan a)

/-- Transition functors taking empty cut lists to empty cut lists. -/
def StrictZero : Prop :=
  ∀ {b c} (e : B.le b c), (F.up e).app (F.zero b) = F.zero c

variable (Z : F.StrictZero) (C : Thin)

/-- Prepend C to the exceptional fibre. Every object of C lies below
the whole total category because its image is the least element in
each other fibre. -/
def prepend (z : F.StrictZero) : Diagram (sum C A) B where
  F := F.F
  up := F.up
  unit := F.unit
  mul := F.mul
  zero := F.zero
  least := F.least
  atBase b := {
    app := Sum.elim (fun _ => F.zero b) (F.atBase b).app
    mono := by
      intro x y h
      change sumLe C A x y at h
      cases x <;> cases y <;> simp only [sumLe] at h <;>
        first | contradiction | exact F.least _ _ | exact (F.atBase b).mono h }
  comp := by
    intro b c e x
    cases x with
    | inl => exact z e
    | inr => exact F.comp e _

def shift (z : F.StrictZero) : Map F.groth (F.prepend C z).groth where
  app
    | ⟨root a,_⟩ => ⟨root (Sum.inr a),True.intro⟩
    | ⟨slot b y,_⟩ => ⟨slot b y,True.intro⟩
    | ⟨cap _,h⟩ => False.elim h
  mono := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    cases x <;> cases y <;> first | exact h | exact False.elim hx | exact False.elim hy

def embed (z : F.StrictZero) : Map (sum C F.groth) (F.prepend C z).groth where
  app := Sum.elim (fun x => ⟨root (Sum.inl x),True.intro⟩) (F.shift C z).app
  mono := by
    intro x y h
    change sumLe C F.groth x y at h
    cases x <;> cases y <;> simp only [sumLe] at h
    · exact h
    · rename_i a u
      obtain ⟨p,hp⟩ := u
      cases p with
      | root => exact True.intro
      | slot b v => exact F.least b v
      | cap => exact False.elim hp
    · exact (F.shift C z).mono h

def extract (z : F.StrictZero) : Map (F.prepend C z).groth (sum C F.groth) where
  app
    | ⟨root (.inl x),_⟩ => .inl x
    | ⟨root (.inr a),_⟩ => .inr ⟨root a,True.intro⟩
    | ⟨slot b y,_⟩ => .inr ⟨slot b y,True.intro⟩
    | ⟨cap _,h⟩ => False.elim h
  mono := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    match x, y with
    | root (.inl _),root (.inl _) => exact h
    | root (.inl _),root (.inr _) => exact True.intro
    | root (.inl _),slot _ _ => exact True.intro
    | root (.inr _),root (.inl _) => exact h
    | root (.inr _),root (.inr _) => exact h
    | root (.inr _),slot _ _ => exact h
    | slot _ _,root (.inl _) => exact False.elim h
    | slot _ _,root (.inr _) => exact False.elim h
    | slot _ _,slot _ _ => exact h
    | cap _,_ => exact False.elim hx
    | _,cap _ => exact False.elim hy

include Z in
theorem contract_prepend (ord : FiniteOrder B) (h : Contracts A ∨ Contracts B) :
    Conical (sum C F.groth) := by
  have c : Contracts (sum C A) ∨ Contracts B :=
    h.imp (fun t => contract_sum (.inr t)) id
  have eq (a) : (F.extract C Z).app ((F.embed C Z).app a) = a := by
    rcases a with x|⟨p,hp⟩
    · rfl
    cases p <;> first | rfl | exact False.elim hp
  intro X K V kan
  exact conical_retract (F.embed C Z) (F.extract C Z) eq ((F.prepend C Z).conical ord c) kan

include Z in
/-- In dimension three with discrete event order the base can itself
be the punctured total category of a flattened two-arrow. This gives
the cone lifting property without a contraction on that base. -/
theorem flattened (G : Diagram C F.groth)
    (first : FiniteOrder B) (second : FiniteOrder F.groth)
    (lower : Contracts A ∨ Contracts B) : Conical G.groth :=
  G.of_join second (F.contract_prepend Z C first lower)

end Diagram
end WeakUnits.Join
