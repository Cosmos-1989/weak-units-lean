module
public import Geometry.ModelTestNerve

@[expose] public section

/-! # The shape functor, evaluation and the Yoneda embedding -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

variable (D : Description V n)

/-- The equivalence takes every realizing shape to the corresponding representable,
including its action on all maps between shapes. -/
def realizationIso :
    Sites.CollapseQuotient.embedding n ≅ shapes D.tests ⋙ nerve D.dense :=
  NatIso.ofComponents (fun x => ObjectProperty.isoMk _
    (comparisonIso (K := ((Sites.CollapseQuotient.embedding n).obj x).obj)
      (L := (view D.tests).obj ⟨D.shape x⟩) (D.represented x))) (by
    intro x y f
    ext1
    ext u t
    exact (D.represented_on ((theta n).mul (show (theta n).hom u.unop x from t) f)).trans
      ((D.tests.comp t f).trans (congrArg (fun a => V.mul a (D.on f)) (D.represented_on t).symm)))

theorem shape_faithful : (shapes D.tests).Faithful :=
  ⟨fun {_ _} {_ _} h => D.on_faithful h⟩

theorem shape_full : (shapes D.tests).Full :=
  ⟨fun {_ _} f => D.on_full f⟩

def value (x : Sites.Shape (theta n)) (T : Base V) :
    ((shapes D.tests).obj x ⟶ T) ≃ (D.view T.val).obj x where
  toFun := D.read
  invFun := D.factor
  left_inv := D.factor_read
  right_inv := D.read_factor

theorem value_pre {x y : Sites.Shape (theta n)} {T : Base V} (f : x ⟶ y)
    (a : (shapes D.tests).obj y ⟶ T) :
    value D x T ((shapes D.tests).map f ≫ a) = (D.view T.val).res f (value D y T a) :=
  D.read_pre f a

theorem value_post {x : Sites.Shape (theta n)} {T S : Base V}
    (a : (shapes D.tests).obj x ⟶ T) (g : T ⟶ S) :
    value D x S (a ≫ g) = (D.map g).app (value D x T a) :=
  D.read_post a g

end
end WeakUnits.Geometry.Unital
