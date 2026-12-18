module
public import WeakUnits.EdgeSquare

@[expose] public section

/-! # A component of a Kan fibre is detected by single vertical edges -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Arc
variable {p : Map X Y} {a b c : X.obj 0} {u v : X.obj 1} {i : Fin 2}

theorem Across.reverse (k : KanFibration p) (h : Across p a b) : Across p b a := by
  obtain ⟨u,rfl,rfl,z⟩ := h
  have e : p.app u = p.app (X.constant (atEnd u 0) 1) :=
    (z.atEnd 0).trans (p.natural _ _).symm
  have w : Across p (atEnd u 0) (atEnd (X.constant (atEnd u 0) 1) 0) := by
    rw [constant]
    exact .refl _ _
  have g := slide k e 0 1 w
  rw [constant] at g
  exact g

theorem Across.chain (k : KanFibration p) (h : Across p a b) (g : Across p b c) :
    Across p a c := by
  obtain ⟨u,rfl,rfl,z⟩ := g
  have e : p.app (X.constant a 1) = p.app u :=
    (p.natural _ _).trans ((congrArg (fun s => Y.constant s 1) h.rel.fixed).trans (z.atEnd 0).symm)
  have w : Across p (atEnd (X.constant a 1) 0) (atEnd u 0) := by
    rw [constant]
    exact h
  have j := slide k e 0 1 w
  rw [constant] at j
  exact j

theorem Rel.compress (k : KanFibration p) (h : Rel p a b) : Across p a b := by
  induction h with
  | step l => exact l
  | rev _ e => exact e.reverse k
  | concat _ _ x y => exact x.chain k y

theorem carry (k : KanFibration p) (h : p.app u = p.app v) (i j : Fin 2)
    (r : Rel p (atEnd u i) (atEnd v i)) : Rel p (atEnd u j) (atEnd v j) :=
  (slide k h i j (r.compress k)).rel

end Arc
end WeakUnits.Pasting
