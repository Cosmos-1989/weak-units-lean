module
public import WeakUnits.Relabel

@[expose] public section

/-!
# Recovering tags on a fixed drawing

A decoration of a history by passive tags is equivalent to the choice
of one tag per box of the drawing. This identification commutes with
changes of tags, and holds on exchange classes.
-/
namespace WeakUnits.Rewriting
open Orders Line

variable {P : Rules} {I J K : Type} {x y : Line P.Edge} {d : I → Tile P} {p q : List I}

theorem label_list [Inhabited J] (nd : p.Nodup) (j : List J) (sz : p.length = j.length) :
    ∃ c : I → J, p.map c = j := by
  classical
  induction p generalizing j with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero sz.symm
    exact ⟨fun _ => default,rfl⟩
  | cons a p ih =>
    cases j with
    | nil => cases sz
    | cons b j =>
      obtain ⟨n,t⟩ := List.nodup_cons.mp nd
      obtain ⟨c,rfl⟩ := ih t j (Nat.succ.inj sz)
      refine ⟨fun i => if i = a then b else c i,?_⟩
      simp only [List.map_cons,ite_true,List.cons.injEq,true_and]
      apply List.map_congr_left
      intro i m
      exact ite_eq_right (show i ≠ a from fun e => n (e ▸ m))

namespace Color

abbrev tiles (d : I → Tile P) (c : I → J) (a : I) : Tile (colored P J).rules :=
  (paint P (c a)).tile (d a)

variable {l k : History (colored P J).rules} {c : I → J}

theorem plot_iff : Plot (tiles d c) x p l y ↔
    Plot d x p ((erase P J).word l) y ∧ p.map c = tags l := by
  constructor
  · intro g
    refine ⟨(erase P J).plot g,?_⟩
    have e {x y : Line (colored P J).rules.Edge} (h : Plot (tiles d c) x p l y) :
        p.map c = tags l := by
      clear g
      induction h with
      | nil => rfl
      | cons m _ ih =>
        obtain ⟨_,_,_,_,_,rfl⟩ := m.unpack
        exact congrArg (List.cons _) ih
    exact e g
  · rintro ⟨h,k⟩
    induction p generalizing x l with
    | nil =>
      obtain ⟨_,rfl⟩ := Plot.nil_iff.mp h
      cases l
      · exact .nil _
      contradiction
    | cons i p ih =>
      cases l with
      | nil => contradiction
      | cons s l =>
        obtain ⟨s',z,l',eq,b,t⟩ := h.open_cons
        change (erase P J).step s :: (erase P J).word l = s' :: l' at eq
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨u,v,w,rfl,rfl,slot⟩ := b.unpack
        obtain ⟨j,r⟩ := List.cons.inj k
        have same : s = ⟨read u,(tiles d c i).rule,read v⟩ := by
          have e := congrArg Step.rule slot
          change s.rule.1 = (d i).rule at e
          change c i = s.rule.2 at j
          have le : s.left = read u := congrArg Step.left slot
          have ri : s.right = read v := congrArg Step.right slot
          rw [← le,← ri,← show s.rule = (tiles d c i).rule from Prod.ext e j.symm]
        rw [same]
        exact .cons (.place _ _ w) (ih t r)

theorem transfer (h : Plot (tiles d c) x p l y) (f : J → K) :
    Plot (tiles d (f ∘ c)) x p ((map P f).word l) y := (map P f).plot h

end Color

/-- A presentation of one two-cell by a drawing. No canonical choice
of widths or names is needed. -/
structure Board (P : Rules) where
  Event : Type
  tile : Event → Tile P
  input : Line P.Edge
  output : Line P.Edge
  order : List Event
  steps : History P
  nodup : order.Nodup
  finite : ∀ i, i ∈ order
  plot : Plot tile input order steps output

namespace Board
open Color

variable (D : Board P)
def path : Path P := ⟨read D.input,read D.output,D.steps,D.plot.run⟩
def state : Cell P := Cell.ofPath D.path

theorem exists_state (a : Cell P) : ∃ D : Board P, D.state = a := by
  obtain ⟨⟨x,y,l,h⟩,rfl⟩ := a.rep
  obtain ⟨C,e,_⟩ := coordinates_boundary h
  exact ⟨⟨_,C.tile,C.input,C.output,List.finRange _,l,List.nodup_finRange _,
    List.mem_finRange,C.plotted⟩,Cell.eq.mpr ⟨e,.refl _⟩⟩

end Board
end WeakUnits.Rewriting
