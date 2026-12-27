module
public import Geometry.RectangularDerived
public import WeakUnits.GlobeDensity
public import WeakUnits.SmallKanReplacement

@[expose] public section

/-! # Functors to arbitrary simplicial sets and their derived units -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
open Pasting (KanObject HEquiv KanTest)
namespace Sites.Right
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W) (F : PositiveDiagram W)

def model : SSet.{0} ⥤ SSet.{0} where
  obj X := diagram (Pasting.Shape.obj (fromSet X))
  map f := arrow (Pasting.Shape.map (extract f))
  map_id X := congrArg arrow (Pasting.Shape.map_id (fromSet X))
  map_comp f g := congrArg arrow (Pasting.Shape.map_comp (extract f) (extract g))

def start : 𝟭 SSet.{0} ⟶ model where
  app X := (Geometry.counit X).inv ≫ arrow (Pasting.Shape.unit (fromSet X))
  naturality _ _ f := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t =>
    congrArg (fun a => a.app (m := n.unop.len) t) (Pasting.Shape.natural (extract f)).symm

theorem start_weak (X : SSet.{0}) : KanTest (extract (start.app X)) :=
  fun k => Pasting.Shape.tested (fromSet X) k

theorem start_mono (X : SSet.{0}) : Mono (start.app X) :=
  (NatTrans.mono_iff_mono_app _).mpr fun i => (mono_iff_injective _).mpr
    (Pasting.Shape.mono (fromSet X) i.unop.len)

theorem start_kan (X : SSet.{0}) : KanObject (fromSet (model.obj X)) :=
  fun i h => Pasting.Shape.kan (fromSet X) i h

theorem detects {X Y : SSet.{0}} (f : X ⟶ Y) :
    HEquiv (extract (model.map f)) ↔ KanTest (extract f) := Pasting.Shape.criterion _

abbrev models (W : Wide C) : PositiveDiagram W ⥤ PositiveDiagram W :=
  (Functor.whiskeringRight _ _ _).obj model

def initial (W : Wide C) : 𝟭 (PositiveDiagram W) ⟶ models W where
  app F := Functor.whiskerLeft F start
  naturality _ _ a := NatTrans.ext (funext fun i => start.naturality (a.app i))

theorem fibrantValues (x) : KanObject ((readPositive ((models W).obj F)).obj x) :=
  fun i h => start_kan (F.obj (op x)) i h

def totalUnit : 𝟭 (PositiveDiagram W) ⟶ models W ⋙ rightDerived L :=
  initial W ≫ Functor.whiskerLeft (models W) (naturalUnit L)

theorem total_factor :
    (totalUnit L).app F = (initial W).app F ≫ derived L ((models W).obj F) := rfl

theorem first_weak : Extension.objectwise ((initial W).app F) :=
  fun i {_} h => start_weak (F.obj i) h

theorem first_mono : Mono ((initial W).app F) :=
  (NatTrans.mono_iff_mono_app _).mpr fun i => start_mono (F.obj i)

end Sites.Right
end
end WeakUnits.Geometry
