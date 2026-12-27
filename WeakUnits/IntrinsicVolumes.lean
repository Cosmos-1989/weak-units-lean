module
public import WeakUnits.IntrinsicPaths
public import WeakUnits.SelectedDiagrams
public import WeakUnits.DiagramEdges

@[expose] public section

/-! # Constructing three-generators with prescribed full two-cells -/
namespace WeakUnits.Rewriting
open Theta Site Interval Enriched Boundary Computad Construction
open Theta.GlobularTest
noncomputable section
namespace IntrinsicTower
variable {O E I J : Type} {P : Rules} {Z : Three P} {C : Computad Z}
open Computad.HorizontalScreen
variable {c : J → Bool → C.two.obj disk₂}
    (h : Admissible row faces₂ C.first.inc C.second.inc c)
abbrev side (c : J → Bool → C.two.obj disk₂) (i : J) (e : Bool) : C.Globe₂ :=
  c i e

def history (c : J → Bool → C.two.obj disk₂) (i : J) (e : Bool) : Path P :=
  (side c i e).principal.val.rep.choose

theorem reads (c : J → Bool → C.two.obj disk₂) (i : J) (e : Bool) :
    (side c i e).principal.val = Cell.ofPath (history c i e) :=
  (side c i e).principal.val.rep.choose_spec

include h in
theorem full (i : J) (e : Bool) : Full (history c i e).src (history c i e).steps :=
  (history_iff (side c i e) (reads c i e)).mp (h.2 i e)

include h in
theorem positive (i : J) (e : Bool) :
    (side c i e).principal.val.src ≠ [] ∧ (side c i e).principal.val.dst ≠ [] := by
  have x := (history c i e).runs.first_positive (full h i e).1
  rw [reads]
  exact ⟨x,(history c i e).runs.keeps_positive x⟩

include h in
theorem words (i : J) (e : Bool) :
    (side c i e).principal.val.src = (side c i false).principal.val.src ∧
    (side c i e).principal.val.dst = (side c i false).principal.val.dst := by
  have y (b) : C.edge₂ (side c i false) b = C.edge₂ (side c i true) b :=
    C.second.inc_inj (x := disk₁)
      ((C.diagram_side _ b).symm.trans ((h.1 i b).trans (C.diagram_side _ b)))
  have t (b) := (C.edge₂_word (side c i true) b).symm.trans
    ((congrArg (fun u : C.graph.Globe₁ => u.total.word) (y b).symm).trans
      (C.edge₂_word (side c i false) b))
  cases e
  · exact ⟨rfl,rfl⟩
  exact ⟨t false,t true⟩

def shape (h : Admissible row faces₂ C.first.inc C.second.inc c) : Signature P.Edge where
  Box := J
  input i := (side c i false).principal.val.src
  output i := (side c i false).principal.val.dst
  positive i := (positive h i false).1
  coPositive i := (positive h i false).2

def volume : Three P where
  shape := shape h
  side e :=
    { insert := fun i : J => history c i e
      src := fun i : J => (congrArg Cell.src (reads c i e).symm).trans (words h i e).1
      dst := fun i : J => (congrArg Cell.dst (reads c i e).symm).trans (words h i e).2 }
  full e := fun i : J => by
    change Full (side c i false).principal.val.src (history c i e).steps
    rw [← (words h i e).1,reads]
    exact full h i e

def stageThree : Computad (volume h) where
  graph := C.graph
  low := C.low
  high := fun i : J =>
    let p := (side c i false).principal
    ⟨_,_,p.property,(Cell.walk p.val C.low _ _).mp p.property⟩

theorem third_sides (i : J) (e : Bool) :
    c i e = (stageThree h).third.side faces₃ i e := by
  let u := side c i e
  let v := (stageThree h).cube_end i e
  have g : u.principal.val = v.principal.val :=
    (reads c i e).trans ((stageThree h).cube_boundary i e).symm
  have w : C.graph.Walk v.src u.principal.val.src v.dst :=
    (congrArg Cell.src g).symm ▸ v.principal.property
  have r := u.principal.property.endpoints w (positive h i e).1
  exact Based.same (Stack.Label.globe_ext g) 0 (Nat.zero_le _) r.1

end IntrinsicTower
end
end WeakUnits.Rewriting
