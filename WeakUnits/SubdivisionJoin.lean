module
public import WeakUnits.SubdivisionTypes
public import WeakUnits.JoinAssembly

@[expose] public section

/-! # Join formulas for the spaces of proper subdivisions -/
namespace WeakUnits.Join.Nerves
open CutMaps
open Pasting (HEquiv SimpIso KanTest)
variable {A B I : Thin}

def withoutLeft (B : Thin) (e : A.Obj → False) : OrderIso B (sum A B) where
  to := Sum.inr
  reflect _ _ := Iff.rfl
  inj := fun {_ _} h => Sum.inr.inj h
  onto := by
    rintro (a|b)
    · exact (e a).elim
    exact ⟨b,rfl⟩

def withoutRight (A : Thin) (e : B.Obj → False) : OrderIso A (sum A B) where
  to := Sum.inl
  reflect _ _ := Iff.rfl
  inj := fun {_ _} h => Sum.inl.inj h
  onto := by
    rintro (a|b)
    · exact ⟨a,rfl⟩
    exact (e b).elim

noncomputable def emptyLeft (B : Thin) (e : A.Obj → False) :
    SimpIso (join (simp A) (simp B)) (simp B) :=
  ((iso (withoutLeft B e)).seq (joinIso A B)).symm

noncomputable def emptyRight (A : Thin) (e : B.Obj → False) :
    SimpIso (join (simp A) (simp B)) (simp A) :=
  ((iso (withoutRight A e)).seq (joinIso A B)).symm

noncomputable def comparison (f : Map I (sum A B)) :
    Pasting.Map (typeOf I) (Pasting.Shape.obj (join (simp A) (simp B))) :=
  Pasting.Shape.map ((map f).thenMap (joinIso A B).to)

theorem join_equiv (f : Map I (sum A B)) (e : HEquiv (induced f)) :
    HEquiv (comparison f) :=
  (Pasting.Shape.criterion _).mpr (KanTest.comp ((Pasting.Shape.criterion _).mp e)
    (KanTest.of_equiv (HEquiv.of_iso (joinIso A B))))

end WeakUnits.Join.Nerves

namespace WeakUnits.Rewriting.Computad
open Interval Stack Strict3 Cube Theta Collapse Join Nerves CutMaps
open Pasting (HEquiv)
variable {P : Rules} {Z : Three P} {C : Computad Z}

/-- Lemma 4.2 for a positive planar arrow, including the atomic case. -/
theorem planar_join (r : C.Globe₂) (h : r.principal.val.count ≠ 0) :
    HEquiv (comparison (A := flags (Subdivision.ideals ((planeBook P).R r.principal.val)))
      (B := (Column.bases (free P).row r.principal.val).rest) (compare₂ r h)) :=
  join_equiv _ (join₂ r h)

/-- Lemma 4.2 for a positive spatial arrow, including the atomic case. -/
theorem spatial_join (r : C.Globe₃) (h : r.principal.val.count ≠ 0) :
    HEquiv (comparison (A := flags (Subdivision.ideals ((spaceBook Z).R r.principal.val)))
      (B := (Over.all (strict Z).high.stack r.principal.val).rest) (compare₃ r h)) :=
  join_equiv _ (join₃ r h)

end WeakUnits.Rewriting.Computad
