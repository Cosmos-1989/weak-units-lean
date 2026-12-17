module
public import WeakUnits.WireExchange

@[expose] public section

/-!
# Transporting a drawing in both directions

The only generator of equality in the planar word calculus is an
exchange. Every exchange lifts to the drawn wires. Conversely every
adjacent transposition of disjoint tiles is a legal exchange.
-/
namespace WeakUnits.Rewriting
open Line Orders
variable {P : Rules} {a b : Tile P} {x y z : Line P.Edge}
    {u v w : Word P} {i j : P.Box}

namespace Draw

theorem realize_lr (f : Draw a x (NW u v w i j) y) (g : Draw b y (SE u v w i j) z) :
    ¬ a.meets b ∧ ∃ mid, Draw b x (NE u v w i j) mid ∧ Draw a mid (SW u v w i j) z := by
  have h : a.right ≤ b.left := (f.forward g).mpr (by simp [NW,SE])
  obtain ⟨p,q,r,e,k,s⟩ := f.lr g h
  have l : u = p := congrArg Step.left e
  have t : w = r := congrArg Step.right k
  have m : i = a.rule := congrArg Step.rule e
  have n : j = b.rule := congrArg Step.rule k
  subst p r i j
  have ev : v = q := by simpa [NW] using congrArg Step.right e
  subst q
  exact ⟨(a.apart b).mpr (.inl h),s⟩

theorem realize_rl (f : Draw a x (NE u v w i j) y) (g : Draw b y (SW u v w i j) z) :
    ¬ a.meets b ∧ ∃ mid, Draw b x (NW u v w i j) mid ∧ Draw a mid (SE u v w i j) z := by
  have h : b.right ≤ a.left := (f.backward g).mpr (by simp [NE,SW])
  obtain ⟨p,q,r,e,k,s⟩ := f.rl g h
  have l : u = p := congrArg Step.left k
  have t : w = r := congrArg Step.right e
  have m : i = b.rule := congrArg Step.rule k
  have n : j = a.rule := congrArg Step.rule e
  subst p r i j
  have ev : v = q := by simpa [SW] using congrArg Step.right k
  subst q
  exact ⟨(a.apart b).mpr (.inr h),s⟩

end Draw

variable {E : Type} {d : E → Tile P} {p q : List E} {l k : History P}

def overlap (d : E → Tile P) (a b : E) : Prop := (d a).meets (d b)

theorem route_rev {R : E → E → Prop} (r : Route R p q) : Route R q p := by
  induction r with
  | refl => exact .refl _
  | swap s t x y a b => exact .swap s t y x b a
  | trans _ _ ih jh => exact jh.trans ih

namespace Plot

theorem permute (h : Plot d x p l y) (r : Route (overlap d) p q) :
    ∃ k, Plot d x q k y ∧ Exchange l k := by
  induction r generalizing l with
  | refl => exact ⟨l,h,.refl _⟩
  | trans _ _ ih jh =>
    obtain ⟨l',p,e⟩ := ih h
    obtain ⟨k,g,t⟩ := jh p
    exact ⟨k,g,e.trans t⟩
  | swap s t i j a _ =>
    obtain ⟨w,r,_,rfl,g,m⟩ := h.split
    cases m with
    | cons f n =>
      cases n with
      | @cons _ _ _ _ _ k _ b tail =>
        obtain ⟨v,u,z,c,e,sigma⟩ := f.swap b a
        exact ⟨_,g.append (.cons c (.cons e tail)),(sigma.suffix k).prepend r⟩

def Transports (d : E → Tile P) (l k : History P) : Prop :=
  ∀ {x y p}, Plot d x p l y → ∃ q, Plot d x q k y ∧ Route (overlap d) p q

theorem Transports.trans {m : History P}
    (f : Transports d l k) (g : Transports d k m) : Transports d l m := by
  intro x y p h
  obtain ⟨_,z,r⟩ := f h
  obtain ⟨_,t,e⟩ := g z
  exact ⟨_,t,r.trans e⟩

theorem swap_transport (d : E → Tile P) (s t : History P) (u v w : Word P) (i j : P.Box) :
    Transports d (s ++ NW u v w i j :: SE u v w i j :: t)
      (s ++ NE u v w i j :: SW u v w i j :: t) ∧
    Transports d (s ++ NE u v w i j :: SW u v w i j :: t)
      (s ++ NW u v w i j :: SE u v w i j :: t) := by
  constructor
  · intro x y p h
    obtain ⟨z,r,_,rfl,g,m⟩ := h.split_steps
    cases m with
    | cons f n =>
      cases n with
      | cons b tail =>
        obtain ⟨dis,_,c,e⟩ := f.realize_lr b
        exact ⟨_,g.append (.cons c (.cons e tail)),.swap _ _ _ _ dis (fun v => dis (Tile.symm v))⟩
  · intro x y p h
    obtain ⟨z,r,_,rfl,g,m⟩ := h.split_steps
    cases m with
    | cons f n =>
      cases n with
      | cons b tail =>
        obtain ⟨dis,_,c,e⟩ := f.realize_rl b
        exact ⟨_,g.append (.cons c (.cons e tail)),.swap _ _ _ _ dis (fun v => dis (Tile.symm v))⟩

theorem transport (d : E → Tile P) (e : Exchange l k) : Transports d l k ∧ Transports d k l := by
  induction e with
  | refl => exact ⟨fun h => ⟨_,h,.refl _⟩,fun h => ⟨_,h,.refl _⟩⟩
  | swap => exact swap_transport _ _ _ _ _ _ _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨Transports.trans ih.1 jh.1,Transports.trans jh.2 ih.2⟩

theorem move (h : Plot d x p l y) (e : Exchange l k) :
    ∃ q, Plot d x q k y ∧ Route (overlap d) p q := (transport d e).1 h

end Plot
end WeakUnits.Rewriting
