module
public import WeakUnits.WireFull

@[expose] public section

/-!
# Cutting out and reusing a window

A witnessed occurrence is a framed history. Removing the two exterior
words from the drawing translates all coordinates by the same amount.
The resulting drawing can be inserted between any other exterior words
at that position.
-/
namespace WeakUnits.Rewriting
open Line
variable {P : Rules} {E : Type} {d : E → Tile P} {p q : List E} {i j : Nat}
    {x y z u v : Line P.Edge} {b : Tile P} {s : Step P} {l k : History P}

def Tile.relative (i : Nat) (a : Tile P) : Tile P := {a with left := a.left - i}

theorem Tile.translate (h : i ≤ b.left) : (b.relative i).covers j ↔ b.covers (i+j) := by
  simp only [Tile.covers,Tile.right,Tile.relative]
  omega

theorem Draw.peel (h : Draw b (u ++ x ++ v) (Step.pad (read u) (read v) s) z)
    (e : read x = s.src) :
    ∃ y, z = u ++ y ++ v ∧ mass u ≤ b.left ∧ Draw (b.relative (mass u)) x s y := by
  obtain ⟨a,c,t,lo,rfl,r⟩ := h.unpack
  obtain ⟨left,rule,right⟩ : read u ++ s.left = read a ∧ s.rule = b.rule ∧
      s.right ++ read v = read c := Step.mk.inj r
  obtain ⟨l,m,rfl,q,k'⟩ := cut (u := s.left ++ P.input s.rule) (v := s.right) e
  obtain ⟨f,g,rfl,fl,gi⟩ := cut q
  have eq : (u ++ f) ++ (g ++ (m ++ v)) = a ++ (b.lower ++ c) := by
    simpa only [List.append_assoc] using lo
  obtain ⟨rfl,eq'⟩ := split_read eq (by rw [read_append,fl,left])
  obtain ⟨rfl,rfl⟩ := split_read eq' (by rw [gi,b.src,rule])
  rw [mass_append] at t
  refine ⟨f ++ b.upper ++ m,by simp,by omega,?_⟩
  have es : (⟨read f,b.rule,read m⟩ : Step P) = s := by rw [fl,← rule,k']
  rw [← es]
  exact Draw.place _ _ (by simp only [Tile.relative]; omega)

theorem Draw.insert (h : Draw (b.relative i) x s y) (le : i ≤ b.left)
    (pos : mass u = i) (v : Line P.Edge) :
    Draw b (u ++ x ++ v) (Step.pad (read u) (read v) s) (u ++ y ++ v) := by
  obtain ⟨l,r,e,rfl,rfl,rfl⟩ := h.unpack
  have t : mass (u ++ l) = b.left := by
    simp only [Tile.relative] at e
    rw [mass_append]
    omega
  simpa [Tile.relative,Step.pad] using Draw.place (a := b) (u ++ l) (r ++ v) t

structure Interior (d : E → Tile P) (i : Nat) (x : Line P.Edge) (p : List E)
    (l : History P) (y : Line P.Edge) : Prop where
  offset : ∀ a ∈ p, i ≤ (d a).left
  plot : Plot (Tile.relative i ∘ d) x p l y

theorem Plot.peel {w : Word P}
    (h : Plot d (u ++ x ++ v) p (frame (read u) (read v) l) z)
    (e : Run (read x) l w) :
    ∃ y, z = u ++ y ++ v ∧ Interior d (mass u) x p l y := by
  induction l generalizing x p with
  | nil =>
    cases h
    exact ⟨x,rfl,fun _ m => by contradiction,.nil _⟩
  | cons a l ih =>
    obtain ⟨r,r'⟩ := Run.cons_iff.mp e
    cases h with
    | cons b g =>
      obtain ⟨y,rfl,k,c⟩ := b.peel r
      obtain ⟨t,j,f⟩ := ih g (c.dst.symm ▸ r')
      refine ⟨t,j,?_,.cons c f.plot⟩
      intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact k
      exact f.offset a m

namespace Interior

theorem insert (h : Interior d i x p l y) (pos : mass u = i) (v : Line P.Edge) :
    Plot d (u ++ x ++ v) p (frame (read u) (read v) l) (u ++ y ++ v) := by
  rcases h with ⟨le,t⟩
  induction t with
  | nil => exact .nil _
  | @cons _ _ _ a _ _ _ f _ ih =>
    exact .cons (Draw.insert (b := d a) f (le a List.mem_cons_self) pos v)
      (ih (fun b m => le b (List.mem_cons_of_mem _ m)))

theorem move (h : Interior d i x p l y) (e : Exchange l k) :
    ∃ q, Interior d i x q k y ∧ Orders.Route (overlap d) p q := by
  obtain ⟨q,g,r⟩ := h.plot.move e
  have lq : ∀ a ∈ q, i ≤ (d a).left := fun a t => h.offset a (r.perm.mem_iff.mpr t)
  refine ⟨q,⟨lq,g⟩,?_⟩
  have trans {s : List E} (le : ∀ a ∈ s, i ≤ (d a).left) (j : Nat) :
      slice d s (i+j) = slice (Tile.relative i ∘ d) s j := by
    apply List.filter_congr
    intro a t
    apply Bool.eq_iff_iff.mpr
    simp only [onGap_true,Function.comp_apply,Tile.translate (le a t)]
  apply route_iff.mpr
  funext k
  by_cases lo : k < i
  · have none {s : List E} (le : ∀ a ∈ s, i ≤ (d a).left) : slice d s k = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a t
      exact fun e => Nat.not_lt_of_ge (Nat.le_trans (le a t) ((onGap_true _ _ _).mp e).1) lo
    rw [none h.offset,none lq]
  have eq : k = i + (k-i) := (Nat.add_sub_of_le (Nat.le_of_not_gt lo)).symm
  rw [eq,trans h.offset,trans lq,slices r]

theorem support (h : Interior d i x p l y) (f : Full (read x) l) (j : Nat) :
    (i ≤ j ∧ j < i + mass x) ↔ Hit d p j := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨a,t,r⟩ := h.plot.full f (g := j-i) (by omega)
    have k := (Tile.translate (h.offset a t)).mp r
    rw [Nat.add_sub_of_le u] at k
    exact ⟨a,t,k⟩
  · rintro ⟨a,t,u⟩
    have r := h.plot.inside t
    have le := h.offset a t
    simp only [Function.comp_apply,Tile.relative,Tile.right] at r
    unfold Tile.covers Tile.right at u
    omega

end Interior
end WeakUnits.Rewriting
