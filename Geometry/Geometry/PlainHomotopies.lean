module
public import Geometry.PlainParameters

@[expose] public section

/-! # The endpoints and restrictions of an actual homotopy -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

variable {X : SetPre (Augmented.cat W)} {A B : Part X} {R : Pre (Augmented.cat W)}
open Inert (domain includePart)

def proj (D : PositiveDiagram W) (K : SSet.{0}) : tensorValue D K ⟶ D where
  app _ := CartesianMonoidalCategory.fst _ _
  naturality _ _ _ := rfl

def time (D : PositiveDiagram W) (j : Fin 2) : D ⟶ tensorValue D Δ[1] where
  app _ := {
    app := fun _ => ↾fun x => (x,Small.encode (Pasting.Cylinder.const j _))
    naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

def tracks (h : Concrete.NoExtra A) (R : Pre (Augmented.cat W)) :
    (Site.space A R).obj 1 ≃ (tensorValue (domain A) Δ[1] ⟶ target R) :=
  (SSet.yonedaEquiv (X := diagram (Site.space A R))).symm.trans (display h R Δ[1])

theorem constant (h : Concrete.NoExtra A) (e : (Site.space A R).obj 0) :
    display h R K (SSet.const (Y := diagram (Site.space A R)) e) =
      proj (domain A) K ≫ vertices h R e := by
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  rfl

theorem at_time (h : Concrete.NoExtra A) (g : (Site.space A R).obj 1) (j : Fin 2) :
    time (domain A) j ≫ tracks h R g =
      vertices h R (Pasting.Arc.atEnd g j) := by
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (Pasting.Arc.pull_end (X := R.obj (some t.unop))
    (g.val (x := some t.unop) s.val s.property) j d.unop.len).symm

theorem along_track (h : Concrete.NoExtra A) (k : Concrete.NoExtra B)
    (i : Below A B) (g : (Site.space B R).obj 1) :
    tracks h R ((select R i).app g) =
      paramMap (includePart i) (𝟙 Δ[1]) ≫ tracks k R g := by
  rfl

end Prescribed
end
end WeakUnits.Geometry.Sites
