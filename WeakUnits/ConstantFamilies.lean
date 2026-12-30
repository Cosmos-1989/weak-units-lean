module
public import WeakUnits.NaturalAssociativity

@[expose] public section

/-! # Points of the terminal shape as constant families of transformations -/
namespace WeakUnits.Theta.Positive.RealizedProduct
open Pasting (Arrow HEquiv Homotopic)
open Pasting.Translation (hold evaluate flip cancel)
open Pasting.Coordinates (joint)
open Rect.Direct (component)
noncomputable section
variable {C : Cat} {X Y Z W : Pre C} {p : Transform W X} {q : Transform W Y}

def constants (Y X : Pre C) : Pasting.Map (X.obj C.pt) (Y.maps X) where
  app v := {
    val t := ⟨fun a => (X.obj t).act a.2 ((X.act (C.last t)).app v),
      fun u a => ((X.obj t).comp u a.2 _).symm⟩
    natural := by
      intro t s k f a
      refine Eq.trans ?_ ((X.act f).natural a.2 _).symm
      exact congrArg ((X.obj t).act a.2) (((X.comp f _ v).trans
        (congrArg (fun g => (X.act g).app v) (C.unique _))).symm) }
  natural := by
    intro m k f v
    apply Transform.ext
    intro t l a
    exact (congrArg ((X.obj t).act a.2) ((X.act (C.last t)).natural f v)).trans
      ((X.obj t).comp a.2 f _)

theorem constants_vertex (Y : Pre C) (x : (X.obj C.pt).obj 0) :
    (constants Y X).app x = (fixed Y x).plain := by
  apply Transform.ext
  intro t k a
  have e : (a.2 : Arrow k 0) = Arrow.drop k :=
    Arrow.ext fun i h => Nat.eq_zero_of_le_zero (a.2.bound i h)
  exact congrArg (fun b => (X.obj t).act b ((X.act (C.last t)).app x)) e

theorem fixed_class (Y : Pre C) {x y : (X.obj C.pt).obj 0}
    (a : (X.obj C.pt).cls x = (X.obj C.pt).cls y) :
    Same (fixed Y x) (fixed Y y) := by
  unfold Same
  rw [← constants_vertex,← constants_vertex]
  exact congrArg (constants Y X).components a

theorem fixed_post (Y : Pre C) (x : (X.obj C.pt).obj 0) (f : Transform X Z) :
    (fixed Y x).thenMap f = fixed Y ((f.val C.pt).app x) := by
  apply Transform.ext
  intro t k _
  exact ((f.val t).natural (Arrow.drop k) _).trans
    (congrArg ((Z.obj t).act (Arrow.drop k)) (f.natural (C.last t) x))

end
end WeakUnits.Theta.Positive.RealizedProduct
