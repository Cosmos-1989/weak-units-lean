module
public import WeakUnits.ReadingPorts

@[expose] public section

/-! # Reading the complete wiring from slices and the ordered boundary -/

namespace WeakUnits.Rewriting
open Line
namespace Connections
variable {P : Rules} {E : Type} {x y z : Line P.Edge} {l : History P} {p : List E}
  {i j k g : Nat} {a b e : E} {s : Step P} {d : E → Tile P} {t : Tile P}
variable {u : Option E}

theorem receiver (h : Plot d x p l y) (v : Through x g i) :
    Follow p l i u j ↔ Receive d y g (slice d p g) u j := by
  induction h generalizing i with
  | nil =>
    constructor
    · intro f
      cases f
      exact ⟨rfl,v⟩
    cases u with
    | some b =>
      rintro ⟨z,_⟩
      cases z
    | none =>
      rintro ⟨_,t⟩
      obtain rfl := through_unique v t
      exact .boundary _
  | @cons x y z e s l p f h ih =>
    by_cases m : (d e).covers g
    · obtain ⟨k,w,t⟩ := incoming f m v
      rw [slice_hit m]
      constructor
      · intro b
        have a : Follow (e :: p) (s :: l) i (some e) k := .enter w
        obtain ⟨rfl,rfl⟩ := b.unique a
        exact ⟨rfl,t⟩
      cases u with
      | none =>
        rintro ⟨r,_⟩
        cases r
      | some b =>
        rintro ⟨a,r⟩
        obtain rfl := Option.some.inj (show some e = some b from a)
        exact t.one r ▸ Follow.enter w
    rw [slice_miss m]
    obtain ⟨k,w,t⟩ := f.missed m v
    rw [← ih t]
    constructor
    · intro a
      cases a with
      | enter r => exact False.elim (exclusive r w)
      | pass r h =>
        obtain rfl := Step.bypass_det w r
        exact h
    exact fun a => .pass w a

def Downstream (d : E → Tile P) (y : Line P.Edge) (p : List E) (a : E) (i : Nat)
    (u : Option E) (j : Nat) : Prop :=
  ∃ g k, OutPort (d a) g i ∧ (slice d p g)[k]? = some a ∧
    Receive d y g ((slice d p g).drop (k+1)) u j

theorem downstream (h : Plot d x p l y) :
    Leads p l a i u j ↔ Downstream d y p a i u j := by
  induction h with
  | nil =>
    constructor
    · intro v
      cases v
    rintro ⟨_,k,_,t,_⟩
    change ([] : List E)[k]? = some a at t
    simp at t
  | @cons x y z e s l p f h ih =>
    constructor
    · intro w
      cases w with
      | here b t =>
        obtain ⟨g,o⟩ := has_out f b
        obtain ⟨m,_,r⟩ := outgoing f o
        refine ⟨g,0,o,?_⟩
        rw [slice_hit m]
        exact ⟨rfl,(receiver h r).mp t⟩
      | later t =>
        obtain ⟨g,k,w,q,b⟩ := ih.mp t
        by_cases m : (d e).covers g
        · refine ⟨g,k+1,w,?_⟩
          rw [slice_hit m]
          exact ⟨q,b⟩
        refine ⟨g,k,w,?_⟩
        rw [slice_miss m]
        exact ⟨q,b⟩
    rintro ⟨g,k,w,q,b⟩
    by_cases m : (d e).covers g
    · rw [slice_hit m] at q b
      cases k with
      | zero =>
        obtain rfl := Option.some.inj (show some e = some a from q)
        obtain ⟨_,v,r⟩ := outgoing f w
        exact .here v ((receiver h r).mpr b)
      | succ k => exact .later (ih.mpr ⟨g,k,w,q,b⟩)
    rw [slice_miss m] at q b
    exact .later (ih.mpr ⟨g,k,w,q,b⟩)

end Connections
end WeakUnits.Rewriting
