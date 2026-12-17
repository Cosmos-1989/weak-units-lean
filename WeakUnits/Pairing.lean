module
public import WeakUnits.EventBook

@[expose] public section

/-! # Identifying the event set of an actual lower product in chosen coordinates -/
namespace WeakUnits.Cutting.Book
open Words Rewriting
variable {G C I J : Type} {M : Model G C} {K : Book M} {x y : C}
    {mul : C → C → C}

structure Pairing (K : Book M) (mul : C → C → C) (x y : C) where
  name : K.E x ⊕ K.E y → K.E (mul x y)
  all : ∀ e, ∃ i, name i = e
  order : ∀ i j, K.R (mul x y) (name i) (name j) ↔ sumOrder (K.R x) (K.R y) i j
  seq : ∀ (u : K.Pair x) (v : K.Pair y), K.top.seq (mul u.left v.left)
    (mul u.right v.right) (mul x y)
  mark : ∀ (u : K.Pair x) (v : K.Pair y) i,
    (Pair.mark (K := K) ⟨_,_,seq u v⟩) (name i) = Sum.elim u.mark v.mark i

namespace Pairing

theorem transfer (D : Events M x I) (F : Events M y J) (H : Events M (mul x y) (I ⊕ J))
    [DecidableEq I] [DecidableEq J]
    (order : H.rel = sumOrder D.rel F.rel)
    (pair : ∀ {a b c f p q}, Split K.top D a b p → Split K.top F c f q →
      Split K.top H (mul a c) (mul b f) (Sum.elim p q)) :
    Nonempty (K.Pairing mul x y) := by
  obtain ⟨l,s⟩ := change_names (K.D x) D
  obtain ⟨r,t⟩ := change_names (K.D y) F
  obtain ⟨w,e⟩ := change_names H (K.D (mul x y))
  have pairing (u : K.Pair x) (v : K.Pair y) :
      ∃ p q, Split K.top D u.left u.right p ∧ Split K.top F v.left v.right q ∧
        Split K.top H (mul u.left v.left) (mul u.right v.right) (Sum.elim p q) := by
    obtain ⟨p,h⟩ := splitting K.top D u.seq
    obtain ⟨q,k⟩ := splitting K.top F v.seq
    exact ⟨p,q,h,k,pair h k⟩
  have seq (u : K.Pair x) (v : K.Pair y) :=
    (pairing u v).choose_spec.choose_spec.2.2.1
  refine ⟨⟨w ∘ Sum.map l r,?_,?_,seq,?_⟩⟩
  · intro i
    obtain ⟨_,_,_,u⟩ := e.inverse
    obtain ⟨g,_,_,a⟩ := s.inverse
    obtain ⟨h,_,_,b⟩ := t.inverse
    suffices ∀ z : I ⊕ J, ∃ k, Sum.map l r k = z by
      obtain ⟨k,q⟩ := this _
      exact ⟨k,(congrArg w q).trans (u i)⟩
    rintro (z|z)
    · exact ⟨.inl (g z),congrArg Sum.inl (a z)⟩
    · exact ⟨.inr (h z),congrArg Sum.inr (b z)⟩
  · intro i j
    refine (e.frame.order _ _).trans ?_
    rw [order]
    cases i <;> cases j
    · exact s.frame.order _ _
    · exact Iff.rfl
    · exact Iff.rfl
    · exact t.frame.order _ _
  intro u v i
  obtain ⟨p,q,m,n,h⟩ := pairing u v
  have a := s.split K.top u.split m
  have b := t.split K.top v.split n
  have c := e.split K.top h (Pair.split (K := K) ⟨_,_,seq u v⟩)
  refine (congrFun c (Sum.map l r i)).trans ?_
  cases i with
  | inl i => exact congrFun a i
  | inr j => exact congrFun b j

end Pairing
end WeakUnits.Cutting.Book

namespace WeakUnits.Rewriting
open Cutting Marked
variable {P : Rules} {Z : Three P}

theorem pair_plane (a b : Cell P) : Nonempty ((planeBook P).Pairing Cell.tensor a b) := by
  classical
  obtain ⟨A,rfl⟩ := Board.exists_state a
  obtain ⟨B,rfl⟩ := Board.exists_state b
  have h : ∃ H : Words.Events (model2 P) (A.state.tensor B.state) (A.Event ⊕ B.Event),
      H.rel = sumOrder A.rel B.rel ∧ ∀ {a b c f p q},
        Split (top2 P) A.events a b p → Split (top2 P) B.events c f q →
        Split (top2 P) H (a.tensor c) (b.tensor f) (Sum.elim p q) := by
    rw [← A.tensor_state B]
    exact ⟨(A.tensor B).events,A.tensor_order B,fun h g => A.paired B h g⟩
  obtain ⟨H,k,l⟩ := h
  exact Book.Pairing.transfer A.events B.events H k l

theorem pair_space {a b : Cell3 Z} {d : Axis} (fit : d.Fits a.src b.src) :
    Nonempty ((spaceBook Z).Pairing d.lower a b) := by
  obtain ⟨_,_,h⟩ := exists_script a
  obtain ⟨_,_,g⟩ := exists_script b
  exact Book.Pairing.transfer h.events g.events (h.product g fit).events
    (Axis.order_product fit h g).2 (fun t v => h.paired g fit t v)

end WeakUnits.Rewriting
