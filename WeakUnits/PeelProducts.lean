module
public import WeakUnits.FoldDescent

@[expose] public section

/-! # Removing a prescribed initial factor from all the first generators -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Peel
variable {G K : U.Ends → Type} {f : Subst G K}
    {x y z a b c : Tile G} {i : Fin 4}

structure Pair (K : U.Ends → Type) where
  front : Tile K
  back : Tile K

theorem Pair.eq {p q : Pair K} (h : p.front = q.front) (e : p.back = q.back) : p = q := by
  cases p; cases q; cases h; cases e; rfl

def Valid (f : Subst G K) (x : Tile G) (p : Pair K) :=
  Vt p.front p.back (f.act x)

def Rule (f : Subst G K) (i : Fin 4) (_ y _ : Tile G) (p q r : Pair K) :=
  if i = 0 then H p.front q.front r.front ∧ H p.back q.back r.back
  else r.front = p.front ∧ Vt p.back (f.act y) r.back

theorem possible {p q : Pair K} (r : Product (free U.next G) i x y z)
    (l : Valid f x p) (t : Valid f y q) :
    ∃ s, Valid f z s ∧ Rule f i x y z p q s := by
  cases r with
  | join h a b =>
    have u := f.products (Product.join (A := free U.next G) h a b)
    rcases Expression.direction h with rfl|rfl
    · obtain ⟨m,n,e,d,k⟩ := square l t u
      exact ⟨⟨m,n⟩,k,e,d⟩
    obtain ⟨n,e,d⟩ := v_assoc l u
    exact ⟨⟨p.front,n⟩,d,rfl,e⟩

structure Data (f : Subst G K) where
  scope : Tile G → Prop
  restrict : ∀ {x y}, scope y → Subword x y → scope x
  base : ∀ {a}, G a → Pair K
  initial : ∀ {a} (g : G a), scope (Tile.symbol g) → Valid f (Tile.symbol g) (base g)

namespace Data
variable (d : Data f)

def fold : PlanarFold G (Pair K) where
  scope := d.scope
  restrict := d.restrict
  valid := Valid f
  atom := d.base
  initial := d.initial
  step := Rule f
  possible p _ l r := Peel.possible p l r

variable {d} {p q r : Pair K}

theorem across (e : d.fold.Join 0 x y z p q r) :
    H p.front q.front r.front ∧ H p.back q.back r.back := e.rule

theorem down (e : d.fold.Join 1 x y z p q r) :
    r.front = p.front ∧ Vt p.back (f.act y) r.back := e.rule

variable (d)

theorem coherent : d.fold.Coherent := by
  constructor
  · intro x y z a b t l m n j k r s p q u v
    exact Pair.eq (((across p).1.assoc (across q).1 (across u).1).unique (across v).1)
      (((across p).2.assoc (across q).2 (across u).2).unique (across v).2)
  · intro x y z a b t l m n j k r s p q u v
    exact Pair.eq (((down q).1.trans (down p).1).trans (down v).1.symm)
      (((down p).2.assoc (down q).2 (f.products u.prod)).unique (down v).2)
  intro x y z w a b c t v l m n o p q r s u g e j k h i btm
  apply Pair.eq
  · have t := (across k).1
    rw [(down e).1,(down j).1] at t
    exact (t.unique (across h).1).trans (down btm).1.symm
  exact ((down e).2.interchange (by decide) (down j).2 (across k).2 (across h).2
    (f.products i.prod)).unique (down btm).2

def split (x : Tile G) := d.fold.evaluate x

theorem valid (h : d.scope x) : Vt (d.split x).front (d.split x).back (f.act x) :=
  PlanarFold.ok (F := d.fold) h

theorem horizontal (e : H x y z) (h : d.scope z) :
    H (d.split x).front (d.split y).front (d.split z).front ∧
    H (d.split x).back (d.split y).back (d.split z).back :=
  across (PlanarFold.on_product d.coherent e h)

theorem vertical (e : Vt x y z) (h : d.scope z) :
    (d.split z).front = (d.split x).front ∧ Vt (d.split x).back (f.act y) (d.split z).back :=
  down (PlanarFold.on_product d.coherent e h)

end Data

end Peel

end
end WeakUnits.Cells.Plane
