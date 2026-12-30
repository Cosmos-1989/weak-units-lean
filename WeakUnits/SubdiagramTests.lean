module
public import WeakUnits.SubfamilyTests

@[expose] public section

/-! # Natural relative paths from tests on all arrows of the indexing category -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Ordinary Positive Positive.PureSite
open Positive.PureSite.Term (Cell Closed sections AtomicFamily)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.Diagram
open CellLevel Bundle Adjoin
open Site.PathRestriction (Solves)
noncomputable section
variable {n : Nat} {J : Category.{0,0}} {L : CellLevel n} {P : J.Obj → Four.{0}}
    {X : SetPre (siteCat n)} {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)}
    {U : Source J (siteCat n)} {Z : Source J (siteCat 4)}
    {R : Indexed.Target J (siteCat 4)}

structure TestDiagram (Z : Source J (siteCat 4)) where
  obj : ∀ a, TestFamily (Z.obj a)
  stable : ∀ {a b x} (f : J.Hom a b) {t : (Z.obj b).obj x},
    (obj b).start.has t → (obj a).start.has ((Z.res f).app t)

namespace TestDiagram
variable (D : TestDiagram Z)

def core : Parts Z := ⟨fun a => (D.obj a).start, D.stable⟩

def allowed (S : Parts Z) := ∀ a, (D.obj a).admits (S.part a)

theorem first : D.allowed D.core := fun a => (D.obj a).first

theorem sub {S : Parts Z} (h : D.allowed S) (a) : Below (D.core.part a) (S.part a) :=
  (D.obj a).least _ (h a)

structure Natural (e : Fin 2 → (maps Z R).obj 0) : Prop where
  whole : Solves (project D.core.inclusion R) e
  finish : ∀ {S}, D.allowed S → Solves (project S.inclusion R) e
  between : ∀ {S T}, D.allowed S → D.allowed T → ∀ i : ∀ a, Below (S.part a) (T.part a),
    Solves (project (S.inclusionInto T i) R)
      (fun j => (project T.inclusion R).app (e j))

theorem combine (e : Fin 2 → (maps Z R).obj 0) (s : R.Splitting)
    (k : ∀ a, InjectiveFibrant (R.obj a))
    (t : ∀ {a b} (f : J.Hom a b), Tests (D.obj b)
      (fun j => (allLabels _ _).app ((cross Z R f).app (e j)))) : D.Natural e := by
  have finish {S} (h : D.allowed S) : Solves (project S.inclusion R) e := by
    apply S.finish s k e
    intro a b f
    exact ((t f).finish (h b)).all
  refine ⟨finish D.first,fun h => finish h,?_⟩
  intro S T h r i
  apply Parts.between _ _ _ s k e
  intro a b f
  exact ((t f).between (h b) (r b) (i b)).all

end TestDiagram

end
end WeakUnits.Theta.Indexed.Computads
