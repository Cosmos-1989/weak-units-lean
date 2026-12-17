module
public import WeakUnits.WalkTopLaws

@[expose] public section

/-! # Lifting generators and identifying their projection -/
namespace WeakUnits.Rewriting
open Axis Cube Display
variable {P : Rules} {G : Incidence P.Edge} {Z : Three P}

namespace Display3
variable (D : Display3 G Z)

noncomputable def model : Strict3 P.Edge where
  low := free P
  high := D.high.algebra
  s := D.high.forget.thenMap (threeSource Z)
  t := D.high.forget.thenMap (threeTarget Z)
  e := D.identities
  se _ := rfl
  te _ := rfl
  top := D.seq
  source h := source (D := D) h
  target h := target (D := D) h
  left := left_id D
  right := right_id D
  assoc h k := associate (D := D) h k
  interchange := by
    intro d a b c f h m n
    cases d
    · exact horizontal_swap (D := D) m n
    · exact vertical_swap (D := D) m n (h rfl)

theorem project_prod (d : Axis) (a b : D.Fam) (h : d.Fits (D.src a) (D.src b)) :
    D.base (D.model.high.prod d a b) = d.lower (D.base a) (D.base b) := by
  cases d
  · rfl
  · exact Family.base_seq (a := a) (b := b) h

end Display3

theorem Values.id_low (Z : Three P) (x : Cell P) :
    (canonical Z).assignment.low.value x = x :=
  (congrFun (Algebra.Hom.ident (free P)).extension.unique x).symm

theorem Values.id_gen (Z : Three P) (z : Z.shape.Box) :
    (canonical Z).assignment.gen z = Cell3.single (atom Z z) := atom_letter Z z

theorem Values.id_ext (Z : Three P) : Extends3 (canonical Z).assignment (fun a => a) where
  source _ := (id_low _ _).symm
  target _ := (id_low _ _).symm
  unit _ := congrArg Cell3.id (id_low _ _).symm
  seq _ := rfl
  lower := fun {d a b} _ => (three_prod Z d a b).symm
  gen _ := (id_gen _ _).symm

structure WalkValues3 (D : Display3 G Z) where
  gen : Z.shape.Box → D.high.Val
  ok : ∀ z i j, G.Walk i (Z.shape.input z) j →
    D.high.valid i j (Cell3.single (atom Z z)) (gen z)

namespace WalkValues3
variable {D : Display3 G Z} (F : WalkValues3 D)

theorem atom_src (Z : Three P) (z : Z.shape.Box) :
    (Cell3.single (atom Z z)).src.src = Z.shape.input z := by
  rw [(Cell3.single_path _).1,atom_side,Cell.src_mk,(Z.side false).src]

noncomputable def letter (z : Z.shape.Box) : D.Fam where
  base := Cell3.single (atom Z z)
  get _ _ _ := F.gen z
  ok := by
    intro x y w
    exact F.ok z x y ((atom_src Z z) ▸
      (show G.Walk x (Cell3.single (atom Z z)).src.src y from w))

noncomputable def assignment : Assign3 Z D.model where
  low := (Values.canonical Z).assignment.low
  gen := F.letter
  src z := (atom_side Z z false).trans (Values.id_low _ _).symm
  dst z := (atom_side Z z true).trans (Values.id_low _ _).symm

noncomputable def value (a : Cell3 Z) : D.Fam := F.assignment.value a

theorem source (a : Cell3 Z) : D.src (F.value a) = a.src :=
  (F.assignment.value_src a).trans (Values.id_low Z _)

theorem target (a : Cell3 Z) : D.dst (F.value a) = a.dst :=
  (F.assignment.value_dst a).trans (Values.id_low Z _)

theorem canonical : Extends3 (Values.canonical Z).assignment (fun a => D.base (F.value a)) where
  source a := (F.source a).trans (Values.id_low _ _).symm
  target a := (F.target a).trans (Values.id_low _ _).symm
  unit x := rfl
  seq := by
    intro a b e
    have k : D.dst (F.value a) = D.src (F.value b) := by rw [F.source,F.target,e]
    exact (congrArg D.base (F.assignment.value_seq e)).trans (Display3.base_top k)
  lower := by
    intro d a b h
    have m : d.Fits (D.src (F.value a)) (D.src (F.value b)) := by rw [F.source,F.source]; exact h
    exact (congrArg D.base (F.assignment.value_lower h)).trans
      ((D.project_prod d _ _ m).trans (three_prod Z d _ _).symm)
  gen z := (congrArg D.base (F.assignment.extends_value.gen z)).trans (Values.id_gen Z z).symm

theorem base (a : Cell3 Z) : D.base (F.value a) = a :=
  congrFun (F.canonical.unique.trans (Values.id_ext Z).unique.symm) a

end WalkValues3
end WeakUnits.Rewriting
