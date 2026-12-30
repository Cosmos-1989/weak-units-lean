module
public import WeakUnits.LocalizedActionSquares

@[expose] public section

/-! # Invariance of small products and sums under equivalences of localizations -/
namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative RelFun)
open Tamsamani Transfer
open Enriched.ViaModels (testCone testCocone)
noncomputable section
variable {A B : Relative.{1,0}} (F : RelFun A B) (h : Ids A) (j : Ids B)
    {X Y Z : A.Obj}

variable {I : Type} {R : I → A.Obj} (d : Equivalence F)

include d

theorem transport_cone (p : ∀ i, A.Hom Y (R i)) (X : A.Obj) :
    Invertible (testCone h (Y := Y) (R := R) p X) ↔
    Invertible (testCone j (Y := F.obj Y) (R := fun i => F.obj (R i))
      (fun i => F.map (p i)) (F.obj X)) := by
  let out := Indexed.map (fun i => action F h j X (R i))
  have v : Invertible out :=
    Indexed.invertible (fun i => maps_kan h X (R i)) (fun i => maps_kan j (F.obj X) (F.obj (R i)))
      (fun i => mapping_equivalence h j d X (R i))
  have sq : Homotopic ((testCone h (Y := Y) (R := R) p X).comp out)
      ((action F h j X Y).comp (testCone j (Y := F.obj Y) (R := fun i => F.obj (R i))
        (fun i => F.map (p i)) (F.obj X))) :=
    Indexed.together (fun i => maps_kan j (F.obj X) (F.obj (R i)))
      (fun i => after_action F h j X (p i))
  have e := mapping_equivalence h j d X Y
  exact ⟨fun t => e.cancel_left ((t.comp v).replace sq),
    fun t => v.cancel_right ((e.comp t).replace sq.symm)⟩

theorem transport_cocone (p : ∀ i, A.Hom (R i) X) (Y : A.Obj) :
    Invertible (testCocone h (X := X) (R := R) p Y) ↔
    Invertible (testCocone j (X := F.obj X) (R := fun i => F.obj (R i))
      (fun i => F.map (p i)) (F.obj Y)) := by
  let out := Indexed.map (fun i => action F h j (R i) Y)
  have v : Invertible out :=
    Indexed.invertible (fun i => maps_kan h (R i) Y) (fun i => maps_kan j (F.obj (R i)) (F.obj Y))
      (fun i => mapping_equivalence h j d (R i) Y)
  have sq : Homotopic ((testCocone h (X := X) (R := R) p Y).comp out)
      ((action F h j X Y).comp (testCocone j (X := F.obj X) (R := fun i => F.obj (R i))
        (fun i => F.map (p i)) (F.obj Y))) :=
    Indexed.together (fun i => maps_kan j (F.obj (R i)) (F.obj Y))
      (fun i => before_action F h j (p i) Y)
  have e := mapping_equivalence h j d X Y
  exact ⟨fun t => e.cancel_left ((t.comp v).replace sq),
    fun t => v.cancel_right ((e.comp t).replace sq.symm)⟩

end
end WeakUnits.Rezk.Kan.MG
