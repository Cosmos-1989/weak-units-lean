module
public import WeakUnits.TranslationWitness

@[expose] public section

/-! # Equivalence of the output is independent of the presentation of an input graph -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Translation
open Arc (fibre)
open Coordinates (joint)
variable {p : Map X A} {q r : Map X B} {u v : A.obj 0}

theorem section_iff {X A B K L : Simp} (p : Map X A) (q r : Map X B)
    (h : TrivialFibration (Coordinates.joint p q)) (a : Map B A) (s : Map K X) (t : Map L X)
    (b : HEquiv (s.thenMap q)) (c : HEquiv (t.thenMap q))
    (u : Homotopic (s.thenMap p) ((s.thenMap q).thenMap a))
    (v : Homotopic (t.thenMap p) ((t.thenMap q).thenMap a)) :
    HEquiv (s.thenMap r) ↔ HEquiv (t.thenMap r) := by
  let e := Classical.choice (TrivialFibration.contracts h)
  let d := (joint a (identity B)).thenMap e.sectionMap
  have test {M : Simp} (z : Map M X) (g : HEquiv (z.thenMap q))
      (f : Homotopic (z.thenMap p) ((z.thenMap q).thenMap a)) :
      HEquiv (z.thenMap r) ↔ HEquiv (d.thenMap r) := by
    have w : Homotopic z ((z.thenMap q).thenMap d) := by
      apply cancel (.of_trivial h)
      exact (paired f (z.thenMap q)).trans (.of_eq (Map.ext fun k =>
        (e.right (a.app (q.app (z.app k)),q.app (z.app k))).symm))
    exact ⟨fun l => HEquiv.cancel_left g (HEquiv.transport (w.post r) l),
      fun l => HEquiv.transport (w.symm.post r) (g.comp l)⟩
  exact (test s b u).trans (test t c v).symm

end Translation
end WeakUnits.Pasting
