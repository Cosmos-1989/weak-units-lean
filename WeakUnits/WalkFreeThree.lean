module
public import WeakUnits.WalkGenerators

@[expose] public section

/-!
# Elimination into values over arbitrary object pairs

The validity relation can impose the prescribed images of the lower
boundary. All legal choices of endpoints are included in the conclusion,
including the endomorphism fibres over the empty word.
-/
namespace WeakUnits.Rewriting.WalkValues3
open Axis Cube Display

variable {P : Rules} {G : Incidence P.Edge} {Z : Three P} {D : Display3 G Z} (F : WalkValues3 D)

structure ExtendsOn (L : D.high.Section) : Prop where
  laws : L.Laws
  gen : ∀ z i j w, L.get (Cell3.single (atom Z z)) i j w = F.gen z
  unit : ∀ (a : Cell P) i j w, L.get (Cell3.id a) i j w = D.unit i a
  top : ∀ {a b : Cell3 Z} {i j}, a.dst = b.src → ∀ u v w,
    L.get (a.seq b) i j w = D.top (L.get a i j u) (L.get b i j v)

noncomputable def sectionOf : D.high.Section :=
  Section.fromMap (D := D.high) F.assignment.hom F.base

theorem at_cell (a : Cell3 Z) : F.sectionOf.family a = F.value a :=
  Section.family_from F.assignment.hom (D := D.high) F.base a

theorem at_unit (x : Cell P) : F.value (Cell3.id x) = D.idle x :=
  (F.assignment.value_id x).trans (congrArg D.idle (Values.id_low Z x))

theorem at_gen (z : Z.shape.Box) : F.value (Cell3.single (atom Z z)) = F.letter z :=
  F.assignment.extends_value.gen z

theorem extends_section : F.ExtendsOn F.sectionOf where
  laws := Section.laws_from F.assignment.hom (D := D.high) F.base
  gen z _ _ w := Family.get_eq ((F.at_cell _).trans (F.at_gen z)) w w
  unit x _ _ w := Family.get_eq ((F.at_cell _).trans (F.at_unit x)) w w
  top := by
    intro a b i j h u v w
    have e : F.sectionOf.family (a.seq b) =
        D.seq (F.sectionOf.family a) (F.sectionOf.family b) := by
      rw [F.at_cell,F.at_cell,F.at_cell]
      exact F.assignment.value_seq h
    have m : D.dst (F.sectionOf.family a) = D.src (F.sectionOf.family b) := h
    exact (Family.get_eq e w (Display3.composable m u)).trans
      (Display3.seq_get m _ u v)

variable {F} {L : D.high.Section}

theorem ExtendsOn.prolongs (h : F.ExtendsOn L) : Extends3 F.assignment L.family where
  source a := (Values.id_low Z a.src).symm
  target a := (Values.id_low Z a.dst).symm
  gen z := Family.ext (a := L.family (Cell3.single (atom Z z))) (b := F.letter z)
    rfl (fun i j w _ => h.gen z i j w)
  unit x := by
    have t : L.family (Cell3.id x) = D.idle x :=
      Family.ext rfl (fun i j w _ => h.unit x i j w)
    exact t.trans (congrArg D.idle (Values.id_low Z x).symm)
  lower := by
    intro d a b e
    cases d
    · exact h.laws.hom.tensor _ _
    · exact h.laws.hom.seq _ _ e
  seq := by
    intro a b e
    have m : D.dst (L.family a) = D.src (L.family b) := e
    refine Family.ext (Display3.base_top m).symm ?_
    intro i j w v
    have u : G.Walk i a.src.src j := by
      change G.Walk i (a.seq b).src.src j at w
      rwa [Cell3.src_seq e] at w
    have t := Display3.next m u
    exact (h.top e u t w).trans (Display3.seq_get m v u t).symm

theorem extension (F : WalkValues3 D) :
    ∃ L, F.ExtendsOn L ∧ ∀ K, F.ExtendsOn K → K = L := by
  refine ⟨F.sectionOf,F.extends_section,?_⟩
  intro K h
  apply Section.ext
  intro a
  exact (congrFun h.prolongs.unique a).trans (F.at_cell a).symm

end WeakUnits.Rewriting.WalkValues3
