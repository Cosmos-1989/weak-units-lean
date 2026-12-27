module
public import WeakUnits.RecoverPortStep

@[expose] public section

/-! # Uniqueness of a scheduled history and the order on the boxes -/
namespace WeakUnits.Rewriting
namespace Connections
variable {P : Rules} {E : Type} {x y : Word P} {l : History P} {p : List E}
  {i j k : Nat} {e a b : E} {s : Step P}
variable {q r : List E} {m n : History P} {w : Nat}
open Orders

/-- Recover the complete history from the input word, the rule in
each position, and the ordered connections. -/
theorem Same.recover (h : Same x.length p l p m) (nd : p.Nodup)
    (e : l.map Step.rule = m.map Step.rule) (len : p.length = l.length)
    (a : Run x l y) (b : Run x m y) : l = m := by
  induction p generalizing x l m with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp (show l.length = 0 from len.symm)
    exact (List.map_eq_nil_iff.mp e.symm).symm
  | cons u p ih =>
    cases a with
    | nil => cases len
    | @cons x y s l z a =>
      cases b with
      | nil => cases e
      | @cons x y t m k b =>
        obtain ⟨g,r⟩ := List.cons.inj e
        subst x
        have w := List.nodup_cons.mp nd
        obtain rfl := h.head w.1 k g
        exact congrArg (List.cons s) (ih (h.tail w.1) w.2 r (Nat.succ.inj len) a b)

theorem before {r : E → Nat} (h : p.Pairwise (fun a b => r a < r b))
    (e : Feeds p l a b) : r a < r b := by
  obtain ⟨i,j,v⟩ := e
  generalize f : some b = u at v
  induction v with
  | here _ e =>
    cases f
    exact (List.pairwise_cons.mp h).1 _ e.mem
  | later _ ih => exact ih (List.pairwise_cons.mp h).2 f

theorem extends_order (nd : p.Nodup) (l : History P) :
    Orders.Extends (Relation.TransGen (Feeds p l)) p := by
  classical
  have z := increasing_positions nd
  exact z.imp fun h e => Nat.lt_asymm h
    (Planar.forward_path (s := p.idxOf) (fun _ _ k => before z k) e)

end Connections
end WeakUnits.Rewriting
