module
public import WeakUnits.FaithfulModelMaps
public import WeakUnits.SmallVerticalEquivalence

@[expose] public section

/-! # Compatibility with precomposition and postcomposition in the localization -/
namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open Ordinary (Relative RelFun)
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
namespace ViaModels
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {A : Relative.{1,0}}
  {F : RelFun A (diagrams M)} {h : MG.Ids A} {X Y Z : A.Obj}

variable (P : Comparison F h)

theorem of_eq {L K : Space.{1} 0} {T : Space.{0} 0} {a b : Hom T L}
    (e : a = b) (r : Hom L K) : Homotopic (a.comp r) (b.comp r) := by
  rw [e]
  exact .refl _

def first (F : RelFun A (diagrams M)) (f : A.Hom X Y) (Z : A.Obj) :
    Hom (space F Y Z) (prod (space F X Y) (space F Y Z)) :=
  ⟨fun {_ k} a => ((constants F X Y).app (p := ()) (k := k) f,a),fun _ _ _ => rfl⟩

def second (F : RelFun A (diagrams M)) (X : A.Obj) (g : A.Hom Y Z) :
    Hom (space F X Y) (prod (space F X Y) (space F Y Z)) :=
  ⟨fun {_ k} a => (a,(constants F Y Z).app (p := ()) (k := k) g),fun _ _ _ => rfl⟩

theorem before (f : A.Hom X Y) (Z : A.Obj) :
    Homotopic ((Basis.asHom ((F.map f).into (F.obj Z).val)).comp (comparison P X Z))
      ((comparison P Y Z).comp (MG.before h f Z)) := by
  refine ((product P X Y Z).equation.pre (first F f Z)).trans ?_
  have eq : (first F f Z).comp (prodMap (comparison P X Y) (comparison P Y Z)) =
      (comparison P Y Z).comp (MG.putLeft h f Z) :=
    Hom.ext fun {_ k} _ => Prod.ext (point P f k) rfl
  exact of_eq eq (MG.localizedProduct h X Y Z)

theorem after (X : A.Obj) (g : A.Hom Y Z) :
    Homotopic ((Basis.asHom ((F.map g).out (F.obj X).val)).comp (comparison P X Z))
      ((comparison P X Y).comp (MG.after h X g)) := by
  refine ((product P X Y Z).equation.pre (second F X g)).trans ?_
  have eq : (second F X g).comp (prodMap (comparison P X Y) (comparison P Y Z)) =
      (comparison P X Y).comp (MG.putRight h X g) :=
    Hom.ext fun {_ k} _ => Prod.ext rfl (point P g k)
  exact of_eq eq (MG.localizedProduct h X Y Z)

end ViaModels
end
end WeakUnits.Rezk.Kan.Enriched
