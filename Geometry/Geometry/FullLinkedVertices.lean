module
public import Geometry.EquivalentLocalization
public import Geometry.FullEdgeLifting

@[expose] public section

/-! # Lifting equivalences of vertices into full subquasicategories -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {x y : X _⦋0⦌}
open SSet.HomotopyCategory (homMk)
open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams Categorical Related)
variable {W : X _⦋1⦌ → Prop} {i j : X ⟶ Y}

def fullVertex (P : X _⦋0⦌ → Prop) (a : X _⦋0⦌) (h : P a) : (full P : SSet) _⦋0⦌ :=
  ⟨a,by
    intro f
    have r : f = 𝟙 _ := Subsingleton.elim _ _
    rw [r, X.map_id]
    exact h⟩

namespace Image

theorem full_linked [X.Quasicategory] {P : X _⦋0⦌ → Prop}
    {a b : (full P : SSet) _⦋0⦌} (h : Linked (X := X) a.val b.val) :
    Linked (X := (full P : SSet)) a b := by
  obtain ⟨t, r⟩ := SimplicialHo.single (K := X) (x := a.val) (y := b.val) h.some.hom
  have e : IsIso (homMk t) := by rw [r]; exact h.some.isIso_hom
  let u := lift_full_edge (P := P) (a := a) (b := b) t
  have : IsIso (homMk u) :=
    (isIso_iff u).mpr (full_iso (P := P) u.edge ((isIso_iff t).mp e))
  exact ⟨asIso (homMk u)⟩

theorem linked_iff {q : X ⟶ Y} [X.Quasicategory] [Y.Quasicategory] (k : Categorical q)
    (a b : X _⦋0⦌) : Linked (X := Y) (q.app _ a) (q.app _ b) ↔ Linked (X := X) a b := by
  have := Marked.on_ho k
  exact ⟨fun h => ⟨(mapHomotopyCategory q).preimageIso h.some⟩, fun h => h.map q⟩

end Image

end
end WeakUnits.Geometry.Joyal
