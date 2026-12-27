module
public import WeakUnits.DiagramOnSieve
public import WeakUnits.EdgeCompression

@[expose] public section

/-! # Relative homotopies from agreement after an objectwise equivalence -/
namespace WeakUnits.Theta.Positive.OnSieve
open Site
open Pasting (Simp Map Arrow KanObject KanFibration HEquiv Homotopy Sub)
open Pasting.Arc (Rel atEnd)
variable {C : Cat} {X Y T : Pre C} {m n : Nat} {x y : C.Obj}

structure Relative (L : C.Obj → Prop) (a b : Transform X T) where
  hom : ∀ x, Homotopy (a.val x) (b.val x)
  natural : ∀ {x y n} (f : C.hom x y) (u : (X.obj y).obj n) (v : Arrow n 1),
    (hom x).run ((X.act f).app u) v = (T.act f).app ((hom y).run u v)
  fixed : ∀ {x n}, L x → ∀ (u : (X.obj x).obj n) (v : Arrow n 1), (hom x).run u v = (a.val x).app u

variable (L : C.Obj → Prop) (l : Stable L)

include l in
theorem relative {f : Transform X Y} (h : ∀ x, HEquiv (f.val x)) (k : InjectiveFibrant T)
    (a b : Transform Y T) (g : ∀ x, L x → a.val x = b.val x)
    (u : f.thenMap a = f.thenMap b) : Nonempty (Relative L a b) := by
  obtain ⟨z,i,j,s⟩ := Rel.compress (kan L l Y k) (reflect L l h k a b g u)
  have v : ((incl L l Y).into T).app z = ((cut L l Y).maps T).constant
      (((incl L l Y).into T).app a.plain) 1 := by
    rw [s.atEnd 0,i]
  let run (x : C.Obj) {n} (t : (Y.obj x).obj n) (r : Arrow n 1) := (z.val x).app (t,r)
  have left (x) {n} (t : (Y.obj x).obj n) :
      run x t (Pasting.Cylinder.const 0 n) = (a.val x).app t :=
    congrArg (fun p : (Y.maps T).obj 0 => (p.val x).app (t,Arrow.drop _)) i
  have right (x) {n} (t : (Y.obj x).obj n) :
      run x t (Pasting.Cylinder.const 1 n) = (b.val x).app t :=
    congrArg (fun p : (Y.maps T).obj 0 => (p.val x).app (t,Arrow.drop _)) j
  refine ⟨⟨fun x => ⟨run x,fun r t w => (z.val x).natural r (t,w),left x,right x⟩,
    fun r t w => z.natural r (t,w),?_⟩⟩
  intro x n h t w
  exact congrArg (fun p : ((cut L l Y).maps T).obj 1 =>
    (p.val x).app (m := n) (⟨t,h⟩,w)) v

end WeakUnits.Theta.Positive.OnSieve
