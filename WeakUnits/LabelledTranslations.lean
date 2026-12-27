module
public import WeakUnits.IdempotentTranslation
public import WeakUnits.ClassRecognition

@[expose] public section

/-! # Identity actions detect the two translations on whole hom objects -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

open Cells
variable {B : Type} {d directions : Nat} {S : Signature B d directions} {U : Layer S}
  {L : Layer U.next} {i : Fin directions} {hi : i.val = d} {R : Parallel L} {a : B} {x y z : U.X a}

namespace Comparison
variable (M : Comparison A L i hi)

open Action
variable {J : Support C}

def labelled (s : Cells.Hom L x y) : Vertex X (M.point x) (M.point y) :=
  ⟨M.label s,(M.source s).trans ((ob X).constant_zero _).symm,
    (M.target s).trans ((ob X).constant_zero _).symm⟩

def Translates (R : Parallel L) (s : Cells.Hom L x x) :=
  R _ (Cells.times L i hi s s) s ∧
    ∀ y : U.X a, Action.Equiv (leftOutput (M.labelled s) (M.point y)) ∧
      Action.Equiv (rightOutput (M.point y) (M.labelled s))

theorem idempotent (d : A.Good J.wreathSystem) (r : M.Detects R) (s : Cells.Hom L x x) :
    R _ (Cells.times L i hi s s) s ↔ Idempotent A (M.labelled s) := by
  have k : Binary A := d.spinal _
  rw [r]
  refine ⟨fun h => ⟨_,M.triangles s s,h⟩,?_⟩
  rintro ⟨u,t,e⟩
  exact (k.compose (M.triangles s s) t (.refl _) (.refl _)).trans e

theorem translates (d : A.Good J.wreathSystem) (r : M.Detects R) (s : Cells.Hom L x x) :
    M.Translates R s ↔ Acts L i hi R s := by
  rw [M.acts (d.spinal _) r x]
  constructor
  · rintro ⟨h,v⟩
    exact id_of_left d ((M.idempotent d r s).mp h) ((v x).1 C.pt)
  intro h
  have w := (Action.criterion d (M.labelled s)).mpr h
  exact ⟨(M.idempotent d r s).mpr w.square,fun _ => ⟨w.left _,w.right _⟩⟩

theorem translations_are_identities (d : A.Good J.wreathSystem) (r : M.Detects R)
    (s : Cells.Hom L x x) (h : Acts L i hi R s) (b : (ob X).obj 0) :
    IsIdentity (leftBase (M.labelled s) b) (leftOutput (M.labelled s) b) ∧
      IsIdentity (rightBase b (M.labelled s)) (rightOutput b (M.labelled s)) :=
  Action.translations d (e := M.labelled s) ((M.acts (d.spinal _) r x s).mp h) b

def HasTranslations (R : Parallel L) :=
  ∀ a (x : U.X a), ∃ s : Cells.Hom L x x, M.Translates R s

theorem has_translations (d : A.Good J.wreathSystem) (r : M.Detects R) :
    M.HasTranslations R := by
  intro a x
  obtain ⟨s,e⟩ := M.units (d.spinal _) r a x
  exact ⟨s,(M.translates d r s).mpr e⟩
end Comparison
end
end Outer

end Positive
end WeakUnits.Theta
