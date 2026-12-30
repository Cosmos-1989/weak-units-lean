module
public import WeakUnits.SubdiagramTests

@[expose] public section

/-! # Preserving the supplied generators suffices for a natural boundary -/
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

variable (S : ∀ a, Adjoin L (P a))
    (M : StrictAction (J := J) (fun a => (S a).out))

def Preserves : Prop :=
  ∀ {a b} (f : J.Hom a b) (i : (S b).labels), ∃ j : (S a).labels,
    move (L.map (M.res f)) ((S b).attach.val i) = (S a).attach.val j

variable (h : Preserves S M)

include h in
theorem stable_generator {a b} (f : J.Hom a b) (x : Cell (L.hi.nerve (S b).out))
    (t : (S b).generator x) : (S a).generator ((L.hi.map (M.res f)).app x) := by
  obtain ⟨i,rfl⟩ := t
  obtain ⟨j,r⟩ := h f i
  exact ⟨j,((L.onDisk (M.res f) _).trans (congrArg L.disk r)).symm⟩

variable (p : ∀ a, AtomicFamily (S a).generator)

include h in
theorem stable_core {a b} (f : J.Hom a b) :
    Extension.Sends (L.hi.map (M.res f)) ((S b).base (p b)) ((S a).base (p a)) := by
  intro x t k
  refine ⟨k.1,fun g => ?_⟩
  have u := stable_generator S M h f _ (k.2 g)
  unfold PureSite.Term.total at u ⊢
  rw [(L.hi.map (M.res f)).natural] at u
  exact u

def testDiagram (h : Preserves S M) (H : Rise (L.hi.source M) (View.height₄.source M)) :
    TestDiagram (View.height₄.source M) where
  obj a := subfamilies (p a) (H.part a)
  stable f _ t := (H.arrow f _ _).mpr (stable_core S M h p f) _ t

end
end WeakUnits.Theta.Indexed.Computads
