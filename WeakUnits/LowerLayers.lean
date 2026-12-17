module
public import WeakUnits.TopInterchange

@[expose] public section

/-!
# Synchronizing decompositions into discrete layers

Each of finitely many three-arrows can be split at once. Empty
histories supply identity layers. Interchange makes a lower product
of splittings a splitting of the product, with a discrete first layer.
-/
namespace WeakUnits.Rewriting
open Axis

variable {P : Rules} {Z : Three P} {d : Axis} {x y : Cell P} {a b c t : Cell3 Z}

theorem Axis.Fits.first (h : d.Fits x y) : d = .vertical → x.dst = y.src :=
  (fits_iff _ _ _).mp h

theorem Axis.Fits.left_triple (h : d.Fits a.src b.src) (k : d.Fits b.src c.src) :
    d.Fits (d.lower a b).src c.src := by
  rw [src_lower h]
  cases d
  · trivial
  · exact (Cell.dst_seq (show a.src.dst = b.src.src from h)).trans k

theorem Axis.Fits.right_triple (h : d.Fits a.src b.src) (k : d.Fits b.src c.src) :
    d.Fits a.src (d.lower b c).src := by
  rw [src_lower k]
  cases d
  · trivial
  · exact Eq.trans (show a.src.dst = b.src.src from h)
      (Cell.src_seq (show b.src.dst = c.src.src from k)).symm

theorem Axis.Fits.stacked (h : vertical.Fits a.src b.src) (k : vertical.Fits c.src t.src) :
    vertical.Fits (horizontal.lower a c).src (horizontal.lower b t).src := by
  have x : a.src.dst = b.src.src := h
  have y : c.src.dst = t.src.src := k
  rw [src_lower (d := horizontal) trivial,src_lower (d := horizontal) trivial]
  change (a.src.tensor c.src).dst = (b.src.tensor t.src).src
  rw [Cell.dst_tensor,Cell.src_tensor,x,y]

theorem Axis.Fits.flat (e : d.Fits a.src b.src) (h : a.Discrete) (k : b.Discrete) :
    d.Fits (flatten ⟨a,h⟩) (flatten ⟨b,k⟩) := by
  rw [fits_iff,flat_dst,flat_src]
  exact e.first

theorem Cell3.Discrete.product (h : a.Discrete) (k : b.Discrete) (e : d.Fits a.src b.src) :
    (d.lower a b).Discrete := (discrete_product e).mpr ⟨h,k⟩

abbrev hfit (a b : Cell3 Z) : horizontal.Fits a.src b.src := trivial

theorem discrete_assoc (h : d.Fits a.src b.src) (k : d.Fits b.src c.src)
    (u : a.Discrete) (v : b.Discrete) (w : c.Discrete) :
    d.lower (d.lower a b) c = d.lower a (d.lower b c) := by
  apply flat_inj (h := (u.product v h).product w (h.left_triple k))
    (k := u.product (v.product w k) (h.right_triple k))
  rw [flatten_prod (h.left_triple k) (u.product v h) w, flatten_prod h u v,
    flatten_prod (h.right_triple k) u (v.product w k), flatten_prod k v w]
  cases d
  · exact Cell.horizontal _ _ _
  exact Cell.assoc (h.flat u v) (k.flat v w)

theorem discrete_middle (h : vertical.Fits a.src b.src) (k : vertical.Fits c.src t.src)
    (u : a.Discrete) (v : b.Discrete) (w : c.Discrete) (z : t.Discrete) :
    horizontal.lower (vertical.lower a b) (vertical.lower c t) =
      vertical.lower (horizontal.lower a c) (horizontal.lower b t) := by
  apply flat_inj (h := (u.product v h).product (w.product z k) (hfit _ _))
    (k := (u.product w (hfit _ _)).product (v.product z (hfit _ _)) (h.stacked k))
  rw [flatten_prod (hfit _ _) (u.product v h) (w.product z k),flatten_prod h u v,
    flatten_prod k w z,flatten_prod (h.stacked k) (u.product w (hfit _ _))
      (v.product z (hfit _ _)),flatten_prod (hfit _ _) u w,flatten_prod (hfit _ _) v z]
  exact Cell.interchange (h.flat u v) (k.flat w z)

structure Layer (a : Cell3 Z) where
  head : Cell3 Z
  tail : Cell3 Z
  simple : head.Discrete
  start : head.src = a.src
  meet : head.dst = tail.src
  finish : tail.dst = a.dst
  eq : a = head.seq tail

namespace Layer

theorem bounded {n : Nat} (h : a.count ≤ n+1) : ∃ p : Layer a, p.tail.count ≤ n := by
  obtain ⟨u,v,k,g,e,f,b,w⟩ := Cell3.peel h
  exact ⟨⟨u,v,k,e,f,b,w⟩,g⟩

def idle (Z : Three P) (x : Cell P) : Layer (Cell3.id (Z := Z) x) :=
  ⟨Cell3.id x,Cell3.id x,Cell3.discrete_id _ _,rfl,rfl,rfl,(Cell3.left _).symm⟩

variable (p : Layer a) (q : Layer b)

theorem first_fit (h : d.Fits a.src b.src) : d.Fits p.head.src q.head.src := by
  rw [p.start,q.start]; exact h

theorem shift : Parallel a.src p.tail.src := by
  rw [← p.meet,← p.start]; exact p.head.parallel

theorem rest_fit (h : d.Fits a.src b.src) : d.Fits p.tail.src q.tail.src :=
  h.replace p.shift q.shift

noncomputable def combine (h : d.Fits a.src b.src) : Layer (d.lower a b) where
  head := d.lower p.head q.head
  tail := d.lower p.tail q.tail
  simple := p.simple.product q.simple (p.first_fit q h)
  start := by rw [src_lower (p.first_fit q h),src_lower h,p.start,q.start]
  meet := by rw [dst_lower (p.first_fit q h),src_lower (p.rest_fit q h),p.meet,q.meet]
  finish := by rw [dst_lower (p.rest_fit q h),dst_lower h,p.finish,q.finish]
  eq := by
    rw [← Axis.interchange (p.first_fit q h) p.meet q.meet]
    exact congr (congrArg d.lower p.eq) q.eq

theorem same (p : Layer a) (q : Layer b) (s : p.head = q.head) (t : p.tail = q.tail) :
    a = b := p.eq.trans (by rw [s,t,← q.eq])

end Layer
end WeakUnits.Rewriting
