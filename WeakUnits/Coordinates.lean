module
public import WeakUnits.WireDrawing

@[expose] public section

/-! # Coordinates and occurrence labels for every history -/
namespace WeakUnits.Rewriting
open Line

variable {P : Rules} {s : Step P} {x y : Word P} {l : History P}

def budget : History P → Nat
  | [] => 0
  | a :: t =>
    let k := budget t
    k + 1 + mass (uniform k (P.output a.rule).tail)

theorem supply (n : Nat) (a : Step P) {u : Line P.Edge}
    (h : read u = a.src)
    (e : Thick (n + 1 + mass (uniform n (P.output a.rule).tail)) u) :
    ∃ (b : Tile P) (v : Line P.Edge), Draw b u a v ∧ Thick n v := by
  obtain ⟨lm,r,rfl,lm',r'⟩ := cut (v := a.right) (u := a.left ++ P.input a.rule) h
  obtain ⟨l,m,rfl,l',m'⟩ := cut lm'
  rw [thick_append,thick_append] at e
  have input : m ≠ [] := fun t => P.positive _ (m'.symm.trans (read_empty.mpr t))
  obtain ⟨w,o,g,h'⟩ := fill (P.coPositive a.rule) (e.1.2.le input)
  let b : Tile P := ⟨mass l,a.rule,m,w,m',o,g.symm⟩
  refine ⟨b,l ++ w ++ r,?_,?_⟩
  · have eq : (⟨read l,b.rule,read r⟩ : Step P) = a := by rw [l',r']
    exact eq ▸ Draw.place (a := b) l r rfl
  · rw [thick_append,thick_append]
    exact ⟨⟨e.1.1.weaken (by omega),h'⟩,e.2.weaken (by omega)⟩

theorem allocate (h : Run x l y) (u : Line P.Edge) (input : read u = x)
    (room : Thick (budget l) u) :
    ∃ v p, Plot (id : Tile P → Tile P) u p l v := by
  induction h generalizing u with
  | nil => exact ⟨u,[],.nil _⟩
  | @cons x y a t e _ ih =>
    obtain ⟨b,w,d,r⟩ := supply (budget t) a (input.trans e) room
    obtain ⟨v,p,k⟩ := ih w d.dst r
    exact ⟨v,b::p,.cons d k⟩

theorem names {α : Type} (a : List α) : (List.finRange a.length).map a.get = a := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp [List.get_eq_getElem]

/-- The finite set of labels remembers occurrences, independently of
whether the same generating box is used several times. -/
structure Coordinates (l : History P) where
  input : Line P.Edge
  output : Line P.Edge
  tile : Fin l.length → Tile P
  plotted : Plot tile input (List.finRange l.length) l output

theorem coordinates_boundary (h : Run x l y) :
    ∃ C : Coordinates l, read C.input = x ∧ read C.output = y := by
  obtain ⟨v,p,t⟩ := allocate h _ (read_uniform (budget l) x) (thick_uniform _ _)
  have k (n : Nat) (e : p.length = n) : ∃ d : Fin n → Tile P, (List.finRange n).map d = p := by
    subst n
    exact ⟨p.get,names p⟩
  obtain ⟨d,r⟩ := k _ t.length
  rw [← r] at t
  have src := read_uniform (budget l) x
  have r := t.run
  rw [src] at r
  exact ⟨⟨_,_,d,t.rename d⟩,src,r.dst_eq h⟩

theorem coordinates (h : Run x l y) : Nonempty (Coordinates l) :=
  let ⟨C,_⟩ := coordinates_boundary h
  ⟨C⟩

end WeakUnits.Rewriting
