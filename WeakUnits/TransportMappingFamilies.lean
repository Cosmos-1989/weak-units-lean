module
public import WeakUnits.IndexedFibrantSpaces
public import WeakUnits.FaithfulModelNaturality
public import WeakUnits.SmallVerticalKan

@[expose] public section

/-! # Transport of mapping space cones and cocones through localization -/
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

open Indexed (family gather)
variable {I : Type}

theorem kan (P : Comparison F h) (X Y : A.Obj) : Fibrant (space F X Y) :=
  Basis.kan_space (Theta.Positive.Entire.mapping_kan _
    (P.theory.fibrant (F.obj Y).property))

def testCone (h : MG.Ids A) {R : I → A.Obj} (p : ∀ i, A.Hom Y (R i)) (X : A.Obj) :=
  gather (A := fun i => MG.maps h X (R i)) fun i => MG.after h X (p i)

def testCocone (h : MG.Ids A) {R : I → A.Obj} (p : ∀ i, A.Hom (R i) X) (Y : A.Obj) :=
  gather (A := fun i => MG.maps h (R i) Y) fun i => MG.before h (p i) Y

def cone (F : RelFun A (diagrams M)) {R : I → A.Obj} (p : ∀ i, A.Hom Y (R i)) (X : A.Obj) :=
  gather (A := fun i => space F X (R i)) fun i => Basis.asHom ((F.map (p i)).out (F.obj X).val)

def cocone (F : RelFun A (diagrams M)) {R : I → A.Obj} (p : ∀ i, A.Hom (R i) X) (Y : A.Obj) :=
  gather (A := fun i => space F (R i) Y) fun i => Basis.asHom ((F.map (p i)).into (F.obj Y).val)

include P

theorem cone_iff {R : I → A.Obj} (p : ∀ i, A.Hom Y (R i)) (X : A.Obj) :
    Invertible (testCone h p X) ↔ Invertible (cone F p X) := by
  let out := Indexed.map (fun i => comparison P X (R i))
  have v : Invertible out :=
    Indexed.invertible (fun i => kan P X (R i)) (fun i => MG.maps_kan h X (R i))
      (fun i => equivalence P X (R i))
  have sq : Homotopic ((cone F p X).comp out) ((comparison P X Y).comp (testCone h p X)) :=
    Indexed.together (fun i => MG.maps_kan h X (R i)) (fun i => after P X (p i))
  exact ⟨fun t => v.cancel_right (((equivalence P X Y).comp t).replace sq.symm),
    fun t => (equivalence P X Y).cancel_left ((t.comp v).replace sq)⟩

theorem cocone_iff {R : I → A.Obj} (p : ∀ i, A.Hom (R i) X) (Y : A.Obj) :
    Invertible (testCocone h p Y) ↔ Invertible (cocone F p Y) := by
  let out := Indexed.map (fun i => comparison P (R i) Y)
  have v : Invertible out :=
    Indexed.invertible (fun i => kan P (R i) Y) (fun i => MG.maps_kan h (R i) Y)
      (fun i => equivalence P (R i) Y)
  have sq : Homotopic ((cocone F p Y).comp out) ((comparison P X Y).comp (testCocone h p Y)) :=
    Indexed.together (fun i => MG.maps_kan h (R i) Y) (fun i => before P (p i) Y)
  exact ⟨fun t => v.cancel_right (((equivalence P X Y).comp t).replace sq.symm),
    fun t => (equivalence P X Y).cancel_left ((t.comp v).replace sq)⟩

end ViaModels
end
end WeakUnits.Rezk.Kan.Enriched
