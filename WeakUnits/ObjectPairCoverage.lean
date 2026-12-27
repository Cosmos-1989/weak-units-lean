module
public import WeakUnits.MiddleCoverage

@[expose] public section

/-! # The lift of any specified object on either side of the span -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View CellLevel
variable {R : Target J (siteCat 4)}
namespace Stage₀
variable (B : Sides R)

/-- Surjectivity on components of object labels. -/
def Covers (B : Sides R) : Prop :=
  ∀ a j (y : (spaceAt (R := R) a).obj 0), ∃ x,
    (spaceAt (R := R) a).cls (value B a j x) = (spaceAt (R := R) a).cls y

theorem connected {K : Simp} {x y : K.obj 0} (k : KanObject K) (e : K.cls x = K.cls y) :
    ∃ z : K.obj 1, atEnd z 0 = x ∧ atEnd z 1 = y := by
  have l : KanFibration (terminate K) := by
    intro L U V i d b _ _
    obtain ⟨q,h⟩ := k i d b
    exact ⟨q,h,PartialMap.ext fun _ _ => rfl⟩
  have u : Components.Path K.edges x y := Quotient.exact e
  have s : Pasting.Arc.Rel (terminate K) x y := u.map id (by
    rintro _ _ ⟨v,rfl,rfl⟩
    exact ⟨v,rfl,rfl,(),rfl⟩)
  obtain ⟨z,t,r,_⟩ := s.compress l
  exact ⟨z,t,r⟩

theorem surjective (H : Common R) (c : Covers B) (a : J.Obj) (j : Fin 2) :
    Function.Surjective (fun t : Triple B a => t.obj j) := by
  have k : KanObject (spaceAt (R := R) a) :=
    object_kan (Lower.injective (H.presents a).lower.lower.lower.fibrant) (peak 0)
  rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
  · intro x
    obtain ⟨y,e⟩ := c a 1 (value B a 0 x)
    obtain ⟨t,u,v⟩ := connected k e.symm
    refine ⟨⟨Fin.cases x (Fin.cases y (fun i => Fin.elim0 i)),t,?_⟩,rfl⟩
    intro i
    rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
    · exact u
    exact v
  intro y
  obtain ⟨x,e⟩ := c a 0 (value B a 1 y)
  obtain ⟨t,u,v⟩ := connected k e
  refine ⟨⟨Fin.cases x (Fin.cases y (fun i => Fin.elim0 i)),t,?_⟩,rfl⟩
  intro i
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
  · exact u
  exact v

end Stage₀

end
end WeakUnits.Theta.Indexed
