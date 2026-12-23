module
public import WeakUnits.VerticalEvaluation

@[expose] public section

/-! # Testing a map of Kan fibrations at representatives of base components -/

namespace WeakUnits.Pasting.Over
open PathObject Arc
variable {X Y A B : Simp} {f : Map X Y} {g : Map A B} (a : Map X A) (b : Map Y B)
  (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))

/-- The induced fibre map at one endpoint is an equivalence exactly when
it is at the other. The bases need not be equivalent or even fibrant. -/
theorem edge_iff (l : KanFibration a) (k : KanFibration b)
    (v : A.obj 1) (i j : Fin 2) :
    HEquiv (map a b h (x := atEnd v i) rfl) ↔
    HEquiv (map a b h (x := atEnd v j) rfl) := by
  let s := walk v
  let t := (paths g).app s
  let r := map (f := paths f) (g := paths g) (paths a) (paths b)
    (fun z => Map.ext fun x => h (z.app x)) (x := s) (y := t) rfl
  have compare (u : Fin 2) :
      HEquiv (map a b h (x := atEnd v u) rfl) ↔ HEquiv r := by
    have e : (evaluationOver a s u).thenMap (map a b h (x := atEnd v u) rfl) =
        r.thenMap (evaluationOver b t u) := rfl
    have w := HEquiv.of_trivial (moves l s u)
    have z := HEquiv.of_trivial (moves k t u)
    exact ⟨fun p => .cancel_right z (e ▸ w.comp p),
      fun p => .cancel_left w (e.symm ▸ p.comp z)⟩
  exact (compare i).trans (compare j).symm

theorem component_iff (l : KanFibration a) (k : KanFibration b)
    {s t : A.obj 0} (e : A.cls s = A.cls t) :
    HEquiv (map a b h (x := s) rfl) ↔ HEquiv (map a b h (x := t) rfl) := by
  have w : Components.Path A.edges s t := Quotient.exact e
  clear e
  induction w with
  | step p =>
    obtain ⟨v,rfl,rfl⟩ := p
    exact edge_iff a b h l k v 0 1
  | rev _ p => exact p.symm
  | concat _ _ p q => exact p.trans q

end WeakUnits.Pasting.Over
