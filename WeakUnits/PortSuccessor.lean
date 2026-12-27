module
public import WeakUnits.WireFull
public import WeakUnits.Coloring

@[expose] public section

/-! # Ordered port connections in a history -/
namespace WeakUnits.Rewriting
namespace Connections
variable {P : Rules} {E : Type} {x y : Word P} {l : History P} {p : List E}
  {i j k : Nat} {e a b : E} {s : Step P}
/-- The input positions in the interval consumed by a step, indexed
from the left starting at zero. -/
def Enters (s : Step P) (i j : Nat) :=
  i = s.left.length + j ∧ j < (P.input s.rule).length

theorem exclusive (f : Enters s i j) (g : s.bypass i k) : False := by
  obtain ⟨rfl,t⟩ := f
  rcases g with ⟨_,_⟩|⟨_,_,_⟩ <;> omega

/-- Trace an input wire forward to a box and its input port or to
a particular output of the whole diagram. -/
inductive Follow : List E → History P → Nat → Option E → Nat → Prop where
  | boundary (i : Nat) : Follow [] [] i none i
  | enter {p : List E} {l : History P} {a : E} {s : Step P} {i j : Nat} : Enters s i j →
      Follow (a :: p) (s :: l) i (some a) j
  | pass {p : List E} {l : History P} {a : E} {b : Option E} {s : Step P} {i j k : Nat} :
      s.bypass i j → Follow p l j b k → Follow (a :: p) (s :: l) i b k

/-- The wires leaving the output ports of named boxes. -/
inductive Leads : List E → History P → E → Nat → Option E → Nat → Prop where
  | here {p : List E} {l : History P} {a : E} {b : Option E} {s : Step P} {j k : Nat} :
      j < (P.output s.rule).length → Follow p l (s.left.length + j) b k →
      Leads (a :: p) (s :: l) a j b k
  | later {p : List E} {l : History P} {a e : E} {b : Option E} {s : Step P} {i j : Nat} :
      Leads p l a i b j → Leads (e :: p) (s :: l) a i b j

theorem Follow.unique {u v : Option E} (f : Follow p l i u j) (g : Follow p l i v k) :
    u = v ∧ j = k := by
  induction f generalizing k v with
  | boundary => cases g; exact ⟨rfl,rfl⟩
  | enter h =>
    cases g with
    | enter t => exact ⟨rfl,Nat.add_left_cancel (h.1.symm.trans t.1)⟩
    | pass t _ => exact False.elim (exclusive h t)
  | pass h _ ih =>
    cases g with
    | enter t => exact False.elim (exclusive t h)
    | pass t w =>
      obtain rfl := Step.bypass_det t h
      exact ih w

theorem Leads.mem {u : Option E} (f : Leads p l a i u j) : a ∈ p := by
  induction f with
  | here => exact List.mem_cons_self
  | later _ ih => exact List.mem_cons_of_mem _ ih

theorem Leads.unique {u v : Option E} (n : p.Nodup)
    (f : Leads p l a i u j) (g : Leads p l a i v k) : u = v ∧ j = k := by
  induction f generalizing k v with
  | here _ h =>
    cases g with
    | here _ t => exact h.unique t
    | later t => exact False.elim ((List.nodup_cons.mp n).1 t.mem)
  | later h ih =>
    cases g with
    | here => exact False.elim ((List.nodup_cons.mp n).1 h.mem)
    | later t => exact ih (List.nodup_cons.mp n).2 t

end Connections
end WeakUnits.Rewriting
