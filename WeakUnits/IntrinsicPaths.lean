module
public import WeakUnits.NerveFullness
public import WeakUnits.RebaseNerveStep
public import WeakUnits.TransportPastingData
public import WeakUnits.LabelledGraph
public import WeakUnits.PathComposition

@[expose] public section

/-! # Constructing a positive computad from arbitrary nerve boundaries -/
namespace WeakUnits.Rewriting
open Theta Site Interval Enriched Boundary Computad Construction
open Theta.GlobularTest
noncomputable section
namespace IntrinsicTower
variable {O E I J : Type} {P : Rules} {Z : Three P} {C : Computad Z}
abbrev graphOf (a : E → Bool → O) : Incidence E :=
  ⟨O,fun i => a i false,fun i => a i true⟩

abbrev stageOne (a : E → Bool → O) := graphOnly (graphOf a)

theorem first_sides (a : E → Bool → O) (i : E) (e : Bool) :
    a i e = (stageOne a).first.side faces₁ i e := by
  rw [edge_ends]
  cases e <;> rfl

variable {a : E → Bool → O} {b : I → Bool → (stageOne a).one.obj disk₁}
    (h : Positive faces₁ (stageOne a).first.inc b)

theorem word_ne (h : Positive faces₁ (stageOne a).first.inc b) (i : I) (e : Bool) :
    (show (graphOf a).Globe₁ from b i e).total.word ≠ [] :=
  fun u => h.2 i e ((HorizontalScreen.path_old (C := stageOne a) (b i e)).mpr u)

def rules (h : Positive faces₁ (stageOne a).first.inc b) : Rules where
  Edge := E
  Box := I
  input i := (show (graphOf a).Globe₁ from b i false).total.word
  output i := (show (graphOf a).Globe₁ from b i true).total.word
  positive i := word_ne h i false
  coPositive i := word_ne h i true

theorem legal : (graphOf a).Legal (rules h).sig := by
  intro i
  change I at i
  let u : (graphOf a).Globe₁ := b i false
  let v : (graphOf a).Globe₁ := b i true
  let G := stageOne a
  have z (e) : G.vertex₁ u e = G.vertex₁ v e :=
    G.first.inc_inj (x := disk₀)
      ((G.path_side u e).symm.trans ((h.1 i e).trans (G.path_side v e)))
  have x : u.total.src = v.total.src := z false
  have y : u.total.dst = v.total.dst := z true
  exact ⟨_,_,u.total.walk,show (graphOf a).Walk u.total.src v.total.word u.total.dst from by
    rw [x,y]
    exact v.total.walk⟩

def stageTwo : Computad (emptyThree (rules h)) :=
  ⟨graphOf a,legal h,fun i => nomatch i⟩

theorem second_sides (i : I) (e : Bool) :
    b i e = (stageTwo h).second.side faces₂ i e := by
  apply Chain.single_ext (A := (graphOf a).paths)
  apply Incidence.Arrow.nonempty_ext (word_ne h i e)
  exact (show (show (graphOf a).Globe₁ from b i e).total.word =
    (if e then (rules h).output i else (rules h).input i) from by cases e <;> rfl).trans
      ((stageTwo h).box_words i e).symm

end IntrinsicTower
end
end WeakUnits.Rewriting
