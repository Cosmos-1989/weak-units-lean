module
public import WeakUnits.CartesianFibres

@[expose] public section

/-! # Descending equivalences along a split base change -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Over
open Arc (fibre)
variable {f : Map X Y} {g : Map A B} (a : Map X A) (b : Map Y B)
  (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))
  {x : A.obj 0} {y : B.obj 0} (w : g.app x = y)

theorem descend (l : KanFibration a) (k : KanFibration b) (u : KanObject A)
    (c : Cartesian a b h) (e : HEquiv f) (s : Map B Y) (t : ∀ {m} (z : B.obj m), b.app (s.app z) = z) :
    HEquiv g := by
  have d := (cartesian_iff a b h l k u).mp c
  have r : HEquiv (Fork.first b g) := HEquiv.cancel_left d e
  obtain ⟨p,i,j⟩ := r
  let m : Map A (Fork.obj b g) :=
    Fork.pair (g.thenMap s) (identity _) (fun v => t (g.app v))
  refine ⟨(s.thenMap p).thenMap (Fork.last b g),
    (i.pre m).post (Fork.last b g),?_⟩
  refine .trans (.of_eq ?_) (.trans ((j.pre s).post b) (.of_eq (Map.ext (fun v => t v))))
  exact Map.ext fun v => (p.app (s.app v)).meet.symm


end Over
end WeakUnits.Pasting
