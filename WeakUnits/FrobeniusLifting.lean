module
public import WeakUnits.DependentFibration

@[expose] public section

/-! # Acyclic monomorphisms retain the left lifting property after base change -/
namespace WeakUnits.Pasting.Frobenius
open Theta (times)
open Cylinder (const)
open PathObject Horn
open Fillers (inc)
noncomputable section
variable {A B C T E X Y Z : Simp} {U R : Sub T} {n m k : Nat}
variable {p : Map E B} {b : Map T B}

theorem transpose_inj {r s : Map (Fork.obj b p) X}
    (e : transpose r = transpose s) : r = s := by
  have l : r.partial = s.partial :=
    curry_inj (b := b) (p := p) (U := full T)
      (congrArg (fun a => Map.partial a) e)
  exact Map.ext fun z => val_eq l z trivial

theorem represent (a : Map T (dep p X)) (e : a.thenMap (proj p X) = b) :
    ∃ x : Map (Fork.obj b p) X, transpose x = a := by
  have v : a.partial.post (proj p X) = b.partial.restr (inc (full T)) :=
    congrArg Map.partial e
  exact ⟨(uncurry b a.partial v).global,congrArg PartialMap.global (curry_uncurry _ v)⟩

theorem base_lift {i : Map A T} {q : Map X Y}
    (h : Fills p) (k : Fills q) (m : ∀ n, Function.Injective (@i.app n)) (v : Theta.VerticalTest i)
    (a : Map (Fork.obj (i.thenMap b) p) X) (c : Map (Fork.obj b p) Y)
    (e : a.thenMap q = (substitute p i b).thenMap c) :
    ∃ r : Map (Fork.obj b p) X, (substitute p i b).thenMap r = a ∧ r.thenMap q = c := by
  have w : (transpose a).thenMap (applyMap p q) = i.thenMap (transpose c) :=
    (natural_target q a).trans ((congrArg transpose e).trans (natural_base i c).symm)
  obtain ⟨l,d,z⟩ := Classifier.lift_mono (preserves_horns h k) m v _ _ w
  have g : l.thenMap (proj p X) = b := congrArg (fun f => Map.thenMap f (proj p Y)) z
  obtain ⟨r,rfl⟩ := represent l g
  exact ⟨r,transpose_inj ((natural_base i r).symm.trans d),
    transpose_inj ((natural_target q r).symm.trans z)⟩

theorem pullback_lift {i : Map A B} {q : Map X Y}
    (h : Fills p) (k : Fills q) (m : ∀ n, Function.Injective (@i.app n)) (v : Theta.VerticalTest i)
    (a : Map (Fork.obj i p) X) (c : Map E Y) (e : a.thenMap q = (Fork.last i p).thenMap c) :
    ∃ r : Map E X, (Fork.last i p).thenMap r = a ∧ r.thenMap q = c := by
  obtain ⟨s,r,d⟩ := base_lift (b := identity B) h k m v a
    ((Fork.last (identity B) p).thenMap c) e
  let j : Map E (Fork.obj (identity B) p) := Fork.pair p (identity E) (fun _ => rfl)
  refine ⟨j.thenMap s,Map.ext ?_,congrArg (fun f => j.thenMap f) d⟩
  intro n x
  refine Eq.trans ?_ (congrArg (fun f => @Map.app (Fork.obj i p) _ f n x) r)
  exact congrArg s.app (Fork.Pair.ext x.meet.symm rfl)

end
end WeakUnits.Pasting.Frobenius
