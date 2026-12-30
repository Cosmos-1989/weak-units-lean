module
public import Geometry.TypedContractionTheorem
public import WeakUnits.ReverseHoles
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-! # The compatibility graph of named occurrences of an actual two-arrow -/
namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
open Rewriting.NamedRegions
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}
    {A : Signature P.Edge} (p : C.Two x y)
    (F : Fill A P.sig) (S : A.Box → (drawing p.val).Event → Prop)
def graph : SimpleGraph A.Box where
  Adj a b := a ≠ b ∧ SideBySide C.graph x y F S a b ∧ SideBySide C.graph x y F S b a
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def valid (a : A.Box) : Prop :=
  Nonempty (Rewriting.Occurrence (drawing p.val) (F.insert a) (S a))

theorem drawn_walk : C.graph.Walk x (drawing p.val).path.src y := by
  change C.graph.Walk x (drawing p.val).state.src y
  rw [drawn]
  exact p.property

theorem adjacent (h : F.Complete) {a b : A.Box} (e : a ≠ b) :
    (graph p F S).Adj a b ↔ SideBySide C.graph x y F S a b :=
  ⟨fun u => u.2.1,fun t => ⟨e,t,swap_holes C.low (drawn_walk p) h t⟩⟩

theorem clique_iff (h : F.Complete) (I : Set A.Box) :
    (graph p F S).IsClique I ↔
      ∀ a b : I, a ≠ b → SideBySide C.graph x y F S a.val b.val := by
  constructor
  · intro g a b d
    exact (g a.property b.property (fun e => d (Subtype.ext e))).2.1
  intro t a u b v d
  exact (adjacent p F S h d).mpr (t ⟨a,u⟩ ⟨b,v⟩ fun e => d (congrArg Subtype.val e))

end
end WeakUnits.Geometry.Occurrence.Plane
