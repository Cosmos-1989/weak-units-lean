module
public import WeakUnits.DwyerKan
public import WeakUnits.EssentialImage

@[expose] public section

/-! # Dwyer–Kan tests on labels meeting every component -/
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

namespace DK
open Action (hom atPair pairFor pair_iff)
open Pasting (HEquiv SimpIso Homotopy Homotopic)
open Unital (outer)
open Unital.Repetition (ground)
variable {X Y T : Pre (wreath C)} (f : Transform X Y) {S : Support C}
    {a b c : (ob X).obj 0}

open Unital.Change (chosen obj forget atV Labels)
open Pasting.Over.Fields (Record)
open Pasting.Families (pi sum)
variable {I : Type} (α : I → (ob X).obj 0) {R : Shape C}

open Pasting.Families (add_equiv kan equiv)
open Unital.Change (local_cover)
open Realization (Local Pointwise)

def Dense := ∀ y : (ob X).obj 0, ∃ i, (ob X).cls (α i) = (ob X).cls y

def FullOn := ∀ i j x, HEquiv ((onHom f (α i) (α j)).val x)

theorem rows_on (k : SegalFibrant S.wreathSystem X) (l : SegalFibrant S.wreathSystem Y)
    (d : FullOn f α) (R : Shape C) : HEquiv ((change f α).val R) := by
  apply HEquiv.cancel_right (HEquiv.of_trivial (decompose_trivial (sends f ∘ α) l R))
  rw [natural]
  refine (HEquiv.of_trivial (decompose_trivial α k R)).comp ?_
  exact add_equiv (fun _ => equiv (fun _ => d _ _ _)
    (fun _ => hom_kan k _ _ _) (fun _ => hom_kan l _ _ _))
    (fun _ => kan (fun _ => hom_kan k _ _ _)) (fun _ => kan (fun _ => hom_kan l _ _ _))

variable {X Y : Pre (theta (n+1))} (f : Transform X Y)
    (α : I → (ob (C := theta n) X).obj 0)

theorem dense_cover (k : SegalFibrant (Support.thetaSystem (n+1)) X) (d : Dense α) :
    Local (n := n+1) (forget (chosen (X := X) α)) := by
  apply local_cover k _ (Pasting.discrete_kan _)
  intro y
  obtain ⟨i,e⟩ := d y
  exact Pasting.ComponentsOf.image_zero.mpr
    ⟨i,(congrArg (ob X).cls ((ob X).constant_zero (α i))).trans e⟩

theorem dense_local (k : SegalFibrant (Support.thetaSystem (n+1)) X)
    (l : SegalFibrant (Support.thetaSystem (n+1)) Y)
    (a : Dense α) (b : Dense (X := Y) (sends f ∘ α)) (d : FullOn f α) :
    Local f := by
  have h : Pointwise (n := n+1) (change f α) := rows_on f α k l d
  exact Local.cancel_left (dense_cover α k a)
    (h.local.comp (dense_cover _ l b))

theorem dense_criterion (k : CompleteSegal X) (l : CompleteSegal Y) (a : Dense α) :
    Pointwise f ↔ Dense (X := Y) (sends f ∘ α) ∧ FullOn f α := by
  constructor
  · intro w
    obtain ⟨e,g⟩ := (criterion _ k l).mp w
    refine ⟨?_,fun i j => g (α i) (α j)⟩
    intro y
    obtain ⟨x,h⟩ := e y
    obtain ⟨i,b⟩ := a x
    exact ⟨i,(congrArg (points f).components b).trans h⟩
  rintro ⟨e,g⟩
  exact (dense_local f α k.fibrant l.fibrant a e g).pointwise k l
end DK
end
end Outer

end Positive
end WeakUnits.Theta
