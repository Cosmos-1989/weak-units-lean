module
public import WeakUnits.ChartExtension

@[expose] public section

/-!
# Descent from presentations

A section of the smaller horizontal part prescribes a constant family
over the entire index. A section of the smaller vertical parameter does
the same. We extend from their union by rank, then enlarge the parameter
over each section by injective fibrancy. Evaluation gives a lift with
both boundary equations.
-/
namespace WeakUnits.Theta.Descent.Charts
open Site CutMaps CutMaps.Nerve
open Pasting (Simp Arrow Sub PartialMap)
variable {C : Cat} {T : Pre C} {X : SetPre C} {A : Part X} {I : Thin}
    {Y : Simp} {U V : Sub Y} {n : Nat}
    (D : Charts A I) (u : Pasting.Below U V)
    (a : Label A (power T V)) (b : Label (full X) (power T U))
    (e : a.post (test T u) = b.restr (top A))

theorem start_cases {x} (s : X.obj x) (t : (tube I Y).obj n)
    (h : (domain (D.index 0) U V s).has t) : A.has s ∨ U.has t.2 := by
  rcases h.2 with p | q
  · exact .inr p
  rcases q (0 : Fin (n+1)) with p | ⟨_,l,_⟩
  · exact .inl p
  exact False.elim (Nat.not_lt_zero _ l)

include e in
theorem start : ∃ f : Family T (D.index 0) U V,
    (∀ {x n} (s : X.obj x) (t : (tube I Y).obj n) h p,
      (f.atSec s).val t h = (a.val s p).val t.2 h.1) ∧
    (∀ {x n} (s : X.obj x) (t : (tube I Y).obj n) h p,
      (f.atSec s).val t h = (b.val s trivial).val t.2 p) := by
  classical
  let v {x n} (s : X.obj x) (t : (tube I Y).obj n)
      (h : (domain (D.index 0) U V s).has t) :=
    if p : A.has s then (a.val s p).val t.2 h.1
    else (b.val s trivial).val t.2 ((start_cases D s t h).resolve_left p)
  have left {x n} (s : X.obj x) (t : (tube I Y).obj n) h (p : A.has s) :
      v s t h = (a.val s p).val t.2 h.1 := dite_eq_left p
  have right {x n} (s : X.obj x) (t : (tube I Y).obj n) h (p : U.has t.2) :
      v s t h = (b.val s trivial).val t.2 p := by
    by_cases q : A.has s
    · exact (left s t h q).trans (Pasting.val_eq (Label.at_eq e s q) t.2 p)
    exact dite_eq_right q
  refine ⟨{atSec := fun s => ⟨v s,?_⟩, natural := ?_},@left,@right⟩
  · rename_i x
    intro m n f t h
    rcases start_cases D _ _ h with p | p
    · rw [left s _ ((domain _ _ _ _).stable f h) p,left s t h p]
      exact PartialMap.natural (a.val _ p) f t.2 h.1
    · rw [right s _ ((domain _ _ _ _).stable f h) (U.stable f p),right s t h p]
      exact PartialMap.natural (b.val s trivial) f t.2 p
  · intro x y n f s t h
    change v _ _ (restricts _ _ _ f s t h) = (T.act f).app (v s t h)
    rcases start_cases D s t h with p | p
    · rw [left _ _ (restricts _ _ _ f s t h) (A.stable f p),left s t h p]
      exact Pasting.val_eq (a.natural f s p) t.2 h.1
    · rw [right _ _ (restricts _ _ _ f s t h) p,right s t h p]
      exact Pasting.val_eq (b.natural f s trivial) t.2 p

theorem iterate (good : ∀ i, Exact T (D.side i) (full _))
    (a₀ : Family T (D.index 0) U V) (k : Nat) :
    ∃ f : Family T (D.index k) U V, Agrees a₀ f := by
  induction k with
  | zero => exact ⟨a₀,fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨f,h⟩ := ih
    obtain ⟨g,l⟩ := next f good
    refine ⟨g,?_⟩
    intro x n s t p q
    have mid : (domain (D.index k) U V s).has t :=
      ⟨p.1,(start_cases D s t p).elim (fun v => .inr fun _ => .inl v) Or.inl⟩
    exact (h s t p mid).trans (l s t mid q)

theorem descend (j : I.Obj) (fib : Injective T)
    (good : ∀ i, Exact T (D.side i) (full _))
    (acyc : ∀ {x} (s : X.obj x), Acyclic I ((D.index D.depth).allow s)) :
    Exact T A (full X) := by
  refine ⟨top _,?_⟩
  intro Y U V u a b e
  obtain ⟨a₀,ha,hb⟩ := start D u a b e
  obtain ⟨f,hf⟩ := iterate D good a₀ D.depth
  obtain ⟨c,hc⟩ := fib _ acyc u f
  refine ⟨evaluate c j,Label.ext ?_,Label.ext ?_⟩
  · intro x s p
    apply PartialMap.ext
    intro n t h
    let w : (tube I Y).obj n := (constant _ j,t)
    have d (k) : (domain (D.index k) U V s).has w := ⟨h,.inr fun _ => .inl p⟩
    exact (hc s w (d _) ⟨h,.inr fun _ => trivial⟩).symm.trans
      ((hf s w (d _) (d _)).symm.trans (ha s w (d _) p))
  · intro x s p
    apply PartialMap.ext
    intro n t h
    let w : (tube I Y).obj n := (constant _ j,t)
    have d (k) : (domain (D.index k) U V s).has w := ⟨u t h,.inl h⟩
    exact (hc s w (d _) ⟨u t h,.inl h⟩).symm.trans
      ((hf s w (d _) (d _)).symm.trans (hb s w (d _) h))

end WeakUnits.Theta.Descent.Charts
