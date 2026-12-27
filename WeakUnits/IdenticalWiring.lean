module
public import WeakUnits.DownstreamPorts

@[expose] public section

/-! # Ordered port wiring is preserved by all exchanges -/
namespace WeakUnits.Rewriting
namespace Connections
variable {P : Rules} {E : Type} {x y : Word P} {l : History P} {p : List E}
  {i j k : Nat} {e a b : E} {s : Step P}
variable {q r : List E} {m n : History P} {w : Nat}
/-- Equality of the entire port wiring on named diagrams with
ordered boundary of input length w. The value none denotes the
external output. No vertical coordinates occur in this relation. -/
structure Same (w : Nat) (p : List E) (l : History P) (q : List E) (m : History P) : Prop where
  inputs : ∀ i, i < w → ∀ b j, Follow p l i b j ↔ Follow q m i b j
  outputs : ∀ a i b j, Leads p l a i b j ↔ Leads q m a i b j

theorem Same.symm (a : Same w p l q m) : Same w q m p l :=
  ⟨fun i h b j => (a.inputs i h b j).symm,fun e i b j => (a.outputs e i b j).symm⟩

theorem Same.trans (a : Same w p l q m) (b : Same w q m r n) : Same w p l r n :=
  ⟨fun i h e j => (a.inputs i h e j).trans (b.inputs i h e j),
    fun e i u j => (a.outputs e i u j).trans (b.outputs e i u j)⟩

theorem Same.feeds (a : Same w p l q m) : Feeds p l = Feeds q m := by
  funext u v
  apply propext
  exact ⟨fun ⟨_,_,h⟩ => ⟨_,_,(a.outputs _ _ _ _).mp h⟩,
    fun ⟨_,_,h⟩ => ⟨_,_,(a.outputs _ _ _ _).mpr h⟩⟩

open Line
variable {d : E → Tile P} {X Y : Line P.Edge}

theorem labels (h : Plot d X p l Y) : l.map Step.rule = p.map (fun i => (d i).rule) := by
  induction h with
  | nil => rfl
  | cons g _ ih =>
    cases g
    exact congrArg (List.cons _) ih

theorem labelled (h : Plot d X p l Y) (k : Plot d X q m Y)
    (e : slice d p = slice d q) : Same (read X).length p l q m := by
  constructor
  · intro i b u j
    obtain ⟨g,t⟩ := through_index (x := X) (by simpa only [read_length] using b)
    rw [receiver h t,receiver k t,e]
  intro a i u j
  rw [downstream h,downstream k]
  unfold Downstream
  rw [e]

/-- Each realization of a linear extension has the same wires. -/
theorem realize (h : Plot d X p l Y) (g : Orders.Route (overlap d) p q) :
    ∃ m, Plot d X q m Y ∧ Exchange l m ∧ Same (read X).length p l q m := by
  obtain ⟨m,k,v⟩ := h.permute g
  exact ⟨m,k,v,labelled h k (slices g)⟩

end Connections
end WeakUnits.Rewriting
