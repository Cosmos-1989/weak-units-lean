module
public import Geometry.HorizontalNerve

@[expose] public section

/-! # Maps on strict simplex fibres with prescribed image vertices -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings push Detected detect_string)

/-- Allow any presentation of the image tuple. -/
def alongTuple (f : Hom A B) (a : Tuple A m) (b : Tuple B m)
    (e : (fun i => f.app (a i)) = b) : strings A a ⟶ strings B b := by
  subst b
  exact push f a

theorem alongTuple_val (f : Hom A B) (a : Tuple A m) (b : Tuple B m)
    (e : (fun i => f.app (a i)) = b) (z : (strings A a) _⦋n⦌) :
    ((alongTuple f a b e).app (op ⦋n⦌) z).val = f.app z.val := by
  subst b
  rfl

theorem alongTuple_detected {f : Hom A B} (d : MG.DK f) (a : Tuple A m) (b : Tuple B m)
    (e : (fun i => f.app (a i)) = b) : Detected (alongTuple f a b e) := by
  subst b
  exact detect_string d a

abbrev Vertices (X : SSet.{1}) (m : ℕ) := Fin (m+1) → X _⦋0⦌

def images (f : X ⟶ Y) (x : Vertices X m) : Vertices Y m := fun i => f.app _ (x i)

def asTuple (x : Vertices X m) : Tuple (nerve X) m := fun i => constantGrid (X := X) (x i)

theorem asTuple_natural (f : X ⟶ Y) (x : Vertices X m) :
    (fun i => (map f).app (asTuple x i)) = asTuple (images f x) := by
  funext i
  exact Grid.ext fun d _ => cut_map f d _

abbrev Maps (x : Vertices X m) := strings (nerve X) (asTuple x)

theorem maps_kan [X.Quasicategory] (x : Vertices X m) : SSet.KanComplex (Maps x) :=
  SegalFibre.kan (fibrant X) _

def applyMap (f : X ⟶ Y) (x : Vertices X m) : Maps x ⟶ Maps (images f x) :=
  alongTuple (map f) _ _ (asTuple_natural f x)

theorem applyMap_val (f : X ⟶ Y) (x : Vertices X m) (z : (Maps x) _⦋n⦌) :
    ((applyMap f x).app (op ⦋n⦌) z).val = Grid.push z.val f :=
  alongTuple_val _ _ _ _ _

theorem applyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Vertices X m) :
    applyMap (f ≫ g) x = applyMap f x ≫ applyMap g (images f x) := by
  apply SSet.hom_ext
  intro j
  let n := j.unop.len
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  change ((applyMap (f ≫ g) x).app (op ⦋n⦌) z).val =
    ((applyMap g (images f x)).app (op ⦋n⦌) ((applyMap f x).app (op ⦋n⦌) z)).val
  rw [applyMap_val,applyMap_val,applyMap_val]
  rfl

theorem applyMap_detected [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (h : Categorical f) (x : Vertices X m) : Detected (applyMap f x) :=
  alongTuple_detected (dk_map h) _ _ _

end
end WeakUnits.Geometry.Rectangular
