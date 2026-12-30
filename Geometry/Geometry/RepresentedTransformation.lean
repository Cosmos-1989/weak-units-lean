module
public import Geometry.DirectedSweep

@[expose] public section

/-! # Checking equations between transformations by their representing simplices -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
/-- An edge representative, with the endpoints recovered from the type of
the arrow. This permits changing the names of diagram objects. -/
def Represents (f : a ⟶ b) (v : X _⦋1⦌) : Prop :=
  ∃ e : X.Edge (objEquiv a) (objEquiv b), e.edge = v ∧ homMk e = f

namespace Represents
variable {f g : a ⟶ b} {v : X _⦋1⦌}

theorem unique (p : Represents f v) (q : Represents g v) : f = g := by
  obtain ⟨e,i,rfl⟩ := p
  obtain ⟨e',j,rfl⟩ := q
  exact congrArg homMk (Edge.ext (i.trans j.symm))

theorem id (a : X.HomotopyCategory) : Represents (𝟙 a) (X.σ 0 (objEquiv a)) :=
  ⟨Edge.id _,rfl,HomotopyCategory.homMk_id _⟩

theorem map (p : Represents f v) (i : X ⟶ Y) :
    Represents ((mapHomotopyCategory i).map f) (i.app _ v) := by
  obtain ⟨e,rfl,rfl⟩ := p
  exact ⟨e.map i,rfl,(mapHomotopyCategory_map_homMk i e).symm⟩

theorem left {d : X.HomotopyCategory} (p : Represents f v) (e : d = a) :
    Represents (eqToHom e ≫ f) v := by
  subst d
  simpa using p

theorem right {d : X.HomotopyCategory} (p : Represents f v) (e : b = d) :
    Represents (f ≫ eqToHom e) v := by
  subst d
  simpa using p

theorem isIso (p : Represents f v) : IsIso f ↔ IsoEdge (X := X) v := by
  obtain ⟨e,rfl,rfl⟩ := p
  exact isIso_iff e

theorem triangle {g : b ⟶ c} {h : a ⟶ c} {v w z : X _⦋1⦌}
    (p : Represents f v) (q : Represents g w) (r : Represents h z)
    (t : X _⦋2⦌) (l : X.δ 2 t = v) (m : X.δ 0 t = w) (n : X.δ 1 t = z) :
    f ≫ g = h := by
  obtain ⟨e,rfl,rfl⟩ := p
  obtain ⟨d,rfl,rfl⟩ := q
  obtain ⟨u,rfl,rfl⟩ := r
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t l m n : Edge.CompStruct e d u)

end Represents

end
end WeakUnits.Geometry.Joyal.Flow
