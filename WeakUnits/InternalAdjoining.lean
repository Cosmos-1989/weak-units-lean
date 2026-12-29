module
public import WeakUnits.StrictThreeFaces

@[expose] public section

/-! # The free extension property expressed entirely in internal cells -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}
variable {I : Type} {P : Tests V n}

/-- An adjoining problem in which the generators and the assigned sides
are cells, and all competing maps are strict functors. -/
structure Generates (F G : Family V) (boundary : Bool → ∀ X, G.obj X → F.obj X)
    (l : V.Hom X Y) (t : I → G.obj Y) (a : I → Bool → F.obj X) : Prop where
  sides : ∀ i e, boundary e Y (t i) = F.map l (a i e)
  universal : ∀ {T : V.Obj} (p : V.Hom X T) (b : I → G.obj T),
    (∀ i e, boundary e T (b i) = F.map p (a i e)) →
    ∃ q : V.Hom Y T, V.mul l q = p ∧ (∀ i, G.map q (t i) = b i) ∧
      ∀ r : V.Hom Y T, V.mul l r = p → (∀ i, G.map r (t i) = b i) → r = q

abbrev Generated {A B : (strict n).Obj} (k : Nat)
    (l : (strict n).Hom A B) (t : I → (cells n (k+1)).obj B)
    (a : I → Bool → (cells n k).obj A) : Prop :=
  Generates (cells n k) (cells n (k+1)) (side n k) l t a

structure Coordinates (U : V.Obj) (F : Family V) where
  read : ∀ {X}, V.Hom U X → F.obj X
  name : ∀ {X}, F.obj X → V.Hom U X
  left : ∀ {X} (f : V.Hom U X), name (read f) = f
  right : ∀ {X} (s : F.obj X), read (name s) = s
  post : ∀ {X Y} (f : V.Hom U X) (p : V.Hom X Y), read (V.mul f p) = F.map p (read f)

def Reading.coordinates (R : Reading D x F) : Coordinates (D.shape x) F :=
  ⟨R.read,R.name,R.name_read,R.read_name,R.post⟩

namespace Coordinates
variable {U : V.Obj} (R : Coordinates U F)

theorem inject {p q : V.Hom U X} (e : R.read p = R.read q) : p = q :=
  (R.left p).symm.trans ((congrArg R.name e).trans (R.left q))

theorem post_eq (p : V.Hom U X) (l : V.Hom X Y) (q : V.Hom U Y) :
    V.mul p l = q ↔ F.map l (R.read p) = R.read q :=
  ⟨fun e => (R.post _ _).symm.trans (congrArg R.read e),
    fun e => R.inject ((R.post _ _).trans e)⟩

theorem name_post (s : F.obj X) (l : V.Hom X Y) :
    V.mul (R.name s) l = R.name (F.map l s) :=
  R.inject ((R.post _ _).trans ((congrArg (F.map l) (R.right _)).trans (R.right _).symm))

end Coordinates

structure FaceData (P : Tests V n) (d : GlobeFaces (Support.thetaSystem n) x y)
    (F G : Family V) (boundary : Bool → ∀ X, G.obj X → F.obj X) where
  lower : Coordinates (P.shape x) F
  upper : Coordinates (P.shape y) G
  face : ∀ {A} b (f : V.Hom (P.shape y) A),
    lower.read (V.mul (P.on (d.face b)) f) = boundary b A (upper.read f)

end
end WeakUnits.StrictTower.Globes
