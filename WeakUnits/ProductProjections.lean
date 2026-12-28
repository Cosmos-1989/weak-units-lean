module
public import WeakUnits.StrictTranslations
public import WeakUnits.PullCoverage
public import WeakUnits.CoverDetectsUnits
public import WeakUnits.PointBoundaries

@[expose] public section

variable {width : Nat}

/-! # The projections away from a filled factor are DK equivalences -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n : Nat}
    {S : Signature B d width} {T : Signature C d width} {R : Signature D d width}

open J (Filled Cellular)
variable {U : Tower width S n} {V : Tower width T n} {p : FaceMap R S} {q : FaceMap R T}

theorem snd_cover (U : Tower width S n) (s : Filled V) (p : FaceMap R S) (q : FaceMap R T) :
    (product q p V U).snd.FibreCover := by
  induction U generalizing C D with
  | last A =>
    cases V with
    | last L =>
      intro a
      constructor
      · rintro ⟨y,x⟩ ⟨y',x'⟩ e
        exact Prod.ext ((s _).2.elim _ _) e
      intro x
      obtain ⟨y⟩ := (s (q.map a)).1
      exact ⟨(y,x),rfl⟩
  | step h A U ih =>
    cases V with
    | step _ L V =>
      constructor
      · intro a x
        obtain ⟨y⟩ := s.1 (q.map a)
        exact ⟨(y,x),rfl⟩
      exact ih s.2 (second q p L A).next (first q p L A).next

theorem fst_cover (U : Tower width S n) (s : Filled V) (p : FaceMap R S) (q : FaceMap R T) :
    (product p q U V).fst.FibreCover := by
  induction U generalizing C D with
  | last A =>
    cases V with
    | last L =>
      intro a
      constructor
      · rintro ⟨x,y⟩ ⟨x',y'⟩ e
        exact Prod.ext e ((s _).2.elim _ _)
      intro x
      obtain ⟨y⟩ := (s (q.map a)).1
      exact ⟨(x,y),rfl⟩
  | step h A U ih =>
    cases V with
    | step _ L V =>
      constructor
      · intro a x
        obtain ⟨y⟩ := s.1 (q.map a)
        exact ⟨(x,y),rfl⟩
      exact ih s.2 (first p q A L).next (second p q A L).next

theorem snd_dk (r : U.Recursive) (s : Filled V) (p : FaceMap R S) (q : FaceMap R T) :
    (product q p V U).snd.cellDK :=
  (snd_cover U s p q).dk r

theorem fst_dk (r : U.Recursive) (s : Filled V) (p : FaceMap R S) (q : FaceMap R T) :
    (product p q U V).fst.cellDK :=
  (fst_cover U s p q).dk r

end
end WeakUnits.Cells.Native.Tower.Tensor
