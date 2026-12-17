module
public import WeakUnits.AssignedTheorem

@[expose] public section

/-! # Simplex-level coordinates for the two legs of a span with prescribed top boundary -/
namespace WeakUnits.Theta
open Site

open Collapse
namespace Rim
variable {C : Cat} {S : Support C} {d : Height S} {z w : C.Obj}
    {K : SetPre C} {X : Pre C} {m : Nat}
    (r : Rim d z w) (a : Transform K.const X) (p : ParallelPair S z K)

noncomputable def insert : Pasting.Map (r.fibre X (p.image a)) ((d.fixed a).obj w) :=
  (r.atPair a p).inv.thenMap ((d.base a w).embed (r.bound p))

theorem over_bound (t : (r.fibre X (p.image a)).obj m) :
    Pair.right ((r.insert a p).app t) = r.bound p :=
  ((r.atPair a p).inv.app t).property

theorem forget_insert (t : (r.fibre X (p.image a)).obj m) :
    ((d.forget a).val w).app ((r.insert a p).app t) = t.val := by
  have step (q : ParallelPair S z K) (h : r.pair (r.bound p) = q)
      (v : (r.fibre X (q.image a)).obj m) :
      let i := (congrArg (fun j : ParallelPair S z K =>
        Pasting.SimpIso ((d.base a w).fibre (r.bound p)) (r.fibre X (j.image a))) h).mp
          (r.identify a (r.bound p))
      Pair.left (i.inv.app v).val = v.val := by cases h; rfl
  exact step p (r.pair_bound p) t

theorem component_insert (t : (r.fibre X (p.image a)).obj m) :
    ((d.fixed a).toPi.val w).app ((r.insert a p).app t) =
      (r.fromFibre a p ((r.fibre X (p.image a)).quotient.app t)).val :=
  (((d.base a w).embed _).quotient_natural _).trans
    (congrArg ((d.base a w).embed _).components ((r.atPair a p).inv.quotient_natural t))

theorem insert_unique (l : ((d.fixed a).obj w).obj m)
    (h : r.sides a (((d.fixed a).toPi.val w).app l) = p)
    (t : (r.fibre X (p.image a)).obj m) (e : ((d.forget a).val w).app l = t.val) :
    l = (r.insert a p).app t := by
  refine Pair.ext (e.trans (r.forget_insert a p t).symm) ?_
  exact r.pair_one (((r.sides_at a l).symm.trans h).trans
    ((r.pair_bound p).symm.trans (congrArg r.pair (r.over_bound a p t).symm)))

theorem insert_onto (l : ((d.fixed a).obj w).obj m)
    (h : r.sides a (((d.fixed a).toPi.val w).app l) = p) :
    ∃ t, (r.insert a p).app (m := m) t = l := by
  have e : Pair.right l = r.bound p :=
    r.pair_one (((r.sides_at a l).symm.trans h).trans (r.pair_bound p).symm)
  let t := (r.atPair a p).to.app (m := m) ⟨l,e⟩
  exact ⟨t,congrArg (fun v => ((d.base a w).embed _).app v)
    ((r.atPair a p).left (n := m) ⟨l,e⟩)⟩

end Rim
end WeakUnits.Theta
