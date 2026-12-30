module
public import Geometry.DirectedTriangles
public import Geometry.DiagramResolution

@[expose] public section

/-! # Natural action on diagrams with a specified edge at every vertex -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
theorem cast {M N : Type*} [Category* M] [Category* N]
    {F G : M ⥤ N} (e : F = G) (x : M) :
    (eqToHom e).app x = eqToHom (congrArg (fun H : M ⥤ N => H.obj x) e) := by
  subst G
  rfl

theorem swept (p : Δ[1] ⊗ X ⟶ Y) (x : X _⦋0⦌) :
    Represents ((sweep p).app (mk (X := X) x)) (atPoint p x) := by
  unfold sweep
  rw [NatTrans.comp_app,NatTrans.comp_app,cast,cast,Functor.whiskerRight_app]
  apply Represents.left
  apply Represents.right
  have e : Represents ((across X).app (mk (X := X) x)) (vertical (X := X) x).edge :=
    ⟨vertical (X := X) x,rfl,rfl⟩
  exact e.map p

abbrev Diag (X T : SSet.{1}) := (diagrams X T).HomotopyCategory

def Acts (p : Δ[1] ⊗ X ⟶ Y) {F G : Diag Y T ⥤ Diag X T} (α : F ⟶ G) : Prop :=
  ∀ g : Y ⟶ T, Represents (α.app (named g)) (directed (p ≫ g))

variable {F G : Diag Y T ⥤ Diag X T} {p : Δ[1] ⊗ X ⟶ Y}

theorem action_exists
    (l : F = pull (endAt _ 0 ≫ p) T) (r : G = pull (endAt _ 1 ≫ p) T) :
    ∃ α : F ⟶ G, Acts p α := by
  have a : F = mapHomotopyCategory (endAt _ 0 ≫ varySource p T) := by
    rw [vary_end]; exact l
  have b : mapHomotopyCategory (endAt _ 1 ≫ varySource p T) = G := by
    rw [vary_end]; exact r.symm
  refine ⟨eqToHom a ≫ sweep (varySource p T) ≫ eqToHom b,?_⟩
  intro g
  rw [NatTrans.comp_app,NatTrans.comp_app,cast,cast,← vary_at]
  exact ((swept _ (vertices Y T g)).right _).left _

theorem Acts.unique {α β : F ⟶ G} (a : Acts p α) (b : Acts p β) : α = β := by
  ext x
  obtain ⟨g,rfl⟩ := (objectOfMap Y T).surjective x
  exact (a g).unique (b g)

end
end WeakUnits.Geometry.Joyal.Flow
