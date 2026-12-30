module
public import Geometry.RecursiveHomCategories

@[expose] public section

/-! # Strict enriched functors induced by arrows of the recursive source -/
namespace WeakUnits.Geometry.GlobularHoms
open CategoryTheory StrictProducts Cells.Native
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Shift.Homs
noncomputable section
variable {n : ℕ}
structure Hom (X Y : Nonunital n) where
  objects : X.O → Y.O
  maps : ∀ x y, X.hom x y ⟶ Y.hom (objects x) (objects y)
  preserve : ∀ x y z,
    X.mul x y z ≫ maps x z =
      (limitFan _ _).lift (Limits.BinaryFan.mk
        ((fan (X.hom x y) (X.hom y z)).fst ≫ maps x y)
        ((fan (X.hom x y) (X.hom y z)).snd ≫ maps y z)) ≫
          Y.mul (objects x) (objects y) (objects z)

variable {C D : Type} {e v : ℕ} {T : Cells.Signature C e v} {R : Cells.Signature D e v}
    {L : Cells.Layer T} {K : Cells.Layer R} {j : e < v}
    {V : Tower v L.next n} {W : Tower v K.next n}
    (r : (Tower.step j L V).Recursive) (s : (Tower.step j K W).Recursive)
    (b : e+1+n ≤ v) {f : Cells.FaceMap T R} {p : Cells.Step f L K}
    {q : Tower.Strict p.next V W}

def onHoms (m : q.Marked) (a : C) : Hom (enriched r b a) (enriched s b (f.map a)) where
  objects := p.val a
  maps x y := action r b s m x y
  preserve x y z := square r b s m x y z

def induced {X Y : Globular (n+1)} (u : X.Recursive) (w : Y.Recursive)
    (l : Union.Raw.Map X Y) (m : l.Marked) :
    Hom (recursiveHoms (n := n) ⟨⟨X,u⟩⟩) (recursiveHoms (n := n) ⟨⟨Y,w⟩⟩) := by
  clear r s b q p f V W j L K T R C D e v
  cases l with
  | step p q =>
    exact onHoms u w (by omega) (Tower.Strict.inner m) PUnit.unit

def recursiveMap {X Y : Source (n+1)} (t : X ⟶ Y) :
    Hom (recursiveHoms X) (recursiveHoms Y) :=
  induced X.val.property Y.val.property (show Arrow X.val Y.val from t).read
    (show Arrow X.val Y.val from t).marked

end
end WeakUnits.Geometry.GlobularHoms
