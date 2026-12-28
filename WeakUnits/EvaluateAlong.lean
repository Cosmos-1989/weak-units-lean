module
public import WeakUnits.TransportTranslation

@[expose] public section

/-! # Independence of the evaluation map from the chosen presentation of triangles -/

namespace WeakUnits.Pasting.Translation
variable {A B X Y : Simp} {p : Map X A} {q r : Map X B} {u : A.obj 0}
open Coordinates (joint)

theorem evaluate_transport {f : Map Y X} (e : HEquiv (joint p q))
    (d : HEquiv (joint (f.thenMap p) (f.thenMap q))) (u : A.obj 0) :
    Homotopic ((evaluate d u).thenMap (f.thenMap r)) ((evaluate e u).thenMap r) := by
  have b := compare e ((evaluate d u).thenMap f) (fixed d u)
  exact (b.trans ((variable_leg d u).post (evaluate e u))).post r

theorem evaluate_along {f : Map Y X} {p' : Map Y A} {q' r' : Map Y B}
    (e : HEquiv (joint p q)) (d : HEquiv (joint p' q'))
    (a : f.thenMap p = p') (b : f.thenMap q = q') (c : f.thenMap r = r') (u : A.obj 0) :
    Homotopic ((evaluate d u).thenMap r') ((evaluate e u).thenMap r) := by
  subst p' q' r'
  exact evaluate_transport e d u

end WeakUnits.Pasting.Translation
