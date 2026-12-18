module
public import WeakUnits.JoinCone
public import WeakUnits.DiscreteKan

@[expose] public section

/-! # The groupoid of subsets and bijections represented by their graphs -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

/-- A simplex in the groupoid of subsets of D. Vertices are partial identities.
We include both orientations of every transport. -/
structure Links (D : Type) (n : Nat) where
  atPair : Fin (n+1) → Fin (n+1) → D → D → Prop
  rev : ∀ {i j a b}, atPair i j a b → atPair j i b a
  mul : ∀ {i j k a b c}, atPair i j a b → atPair j k b c → atPair i k a c
  diag : ∀ {i a b}, atPair i i a b → a = b
  move : ∀ {i a}, atPair i i a a → ∀ j, ∃ b, atPair i j a b

namespace Links
variable (r : Links D n) {i j : Fin (n+1)} {a b c : D}

theorem src (u : r.atPair i j a b) : r.atPair i i a a := r.mul u (r.rev u)
theorem dst (u : r.atPair i j a b) : r.atPair j j b b := r.src (r.rev u)
theorem det (u : r.atPair i j a b) (v : r.atPair i j a c) : b = c := r.diag (r.mul (r.rev u) v)

theorem ext {p q : Links D n}
    (h : ∀ i j a b, p.atPair i j a b ↔ q.atPair i j a b) : p = q := by
  cases p; cases q
  cases funext fun i => funext fun j => funext fun a => funext fun b => propext (h i j a b)
  rfl

def pull (f : Op m n) : Links D m where
  atPair i j := r.atPair (f.app i) (f.app j)
  rev := r.rev
  mul := r.mul
  diag := r.diag
  move h j := r.move h (f.app j)

def groupoid (D : Type) : Space where
  obj := Links D
  pull u r := r.pull u
  unit _ := rfl
  comp _ _ _ := rfl

/-- The graph of a bijection from new vertices to the old subset. -/
structure Leg (t : D → Prop) where
  rel : D → D → Prop
  dst : ∀ {x a}, rel x a → t a
  det : ∀ {x a b}, rel x a → rel x b → a = b
  inj : ∀ {x y a}, rel x a → rel y a → x = y
  onto : ∀ a, t a → ∃ x, rel x a

def trivialLeg (p : D → Prop) : Leg p :=
  ⟨fun x a => x = a ∧ p a,fun h => h.2,fun h k => h.1.symm.trans k.1,
    fun h k => h.1.trans k.1.symm,fun a t => ⟨a,rfl,t⟩⟩

def change (f : ∀ i, Leg (fun a => r.atPair i i a a)) : Links D n where
  atPair i j x y := ∃ a b, (f i).rel x a ∧ r.atPair i j a b ∧ (f j).rel y b
  rev := by rintro i j _ _ ⟨a,b,u,v,w⟩; exact ⟨b,a,w,r.rev v,u⟩
  mul := by
    rintro i j k _ _ _ ⟨a,b,u,v,w⟩ ⟨c,d,e,g,h⟩
    cases (f j).det w e
    exact ⟨a,d,u,r.mul v g,h⟩
  diag := by
    rintro i _ _ ⟨a,b,u,v,w⟩
    cases r.diag v
    exact (f i).inj u w
  move := by
    rintro i x ⟨a,b,u,v,w⟩ j
    obtain ⟨c,e⟩ := r.move (r.src v) j
    obtain ⟨y,g⟩ := (f j).onto c (r.dst e)
    exact ⟨y,a,c,u,e,g⟩

end Links
end Covering
end WeakUnits.Join
