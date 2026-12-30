module
public import Geometry.GenuineSiteResolution
public import WeakUnits.DiagramHomotopy

@[expose] public section

/-! # The action of the standard right Kan extension on probes -/
namespace WeakUnits.Geometry.Sites.Right
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive Theta.Positive.Ran
open Pasting (KanTest)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W) {Y Z : Positive.Space V} {F G : PositiveDiagram V}
/-- On the representable-probe formula, functoriality of right Kan
extension is postcomposition in each mapping space. -/
def actOnProbes (a : Mor Y Z) : Mor (Strict.obj L Y) (Strict.obj L Z) where
  val x := a.out (Strict.probe L x)
  natural _ _ _ := rfl

theorem eval_natural (a : Mor Y Z) :
    (index L).op.whiskerLeft (positiveMap (actOnProbes L a)) ≫ evaluation L Z =
      evaluation L Y ≫ positiveMap a :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem canonical_natural (a : Mor Y Z) :
    (canonical L Y).hom ≫ (standard L).map (positiveMap a) =
      positiveMap (actOnProbes L a) ≫ (canonical L Z).hom := by
  apply Functor.hom_ext_of_isRightKanExtension _ (counit L Z)
  have h : (index L).op.whiskerLeft ((standard L).map (positiveMap a)) ≫ counit L Z =
      counit L Y ≫ positiveMap a :=
    ((index L).op.ranCounit (H := SSet.{0})).naturality _
  erw [Functor.whiskerLeft_comp,Functor.whiskerLeft_comp,Category.assoc,Category.assoc,
    h,← Category.assoc,canonical_fac,canonical_fac,eval_natural]

def computed (L : Index V W) (F : PositiveDiagram V) :
    candidate L (readPositive F) ≅ (standard L).obj F :=
  canonical L _ ≪≫ (standard L).mapIso (recoverPositive F)

theorem recover_map (a : F ⟶ G) :
    (recoverPositive F).hom ≫ a = positiveMap (readPositiveMap a) ≫ (recoverPositive G).hom :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem paste {A B : Type*} [Category* A] [Category* B] (R : A ⥤ B)
    {X Y U Z : A} {D E : B} {f : U ⟶ X} {g : Z ⟶ Y} {a : X ⟶ Y} {b : U ⟶ Z}
    {c : D ⟶ E} {p : D ⟶ R.obj U} {q : E ⟶ R.obj Z}
    (h : f ≫ a = b ≫ g) (e : p ≫ R.map b = c ≫ q) :
    (p ≫ R.map f) ≫ R.map a = c ≫ q ≫ R.map g := by
  rw [Category.assoc,← R.map_comp,h,R.map_comp,← Category.assoc,e,Category.assoc]

theorem computed_natural (a : F ⟶ G) :
    (computed L F).hom ≫ (standard L).map a =
      positiveMap (actOnProbes L (readPositiveMap a)) ≫ (computed L G).hom :=
  paste (standard L) (recover_map a) (canonical_natural L (readPositiveMap a))

end
end WeakUnits.Geometry.Sites.Right
