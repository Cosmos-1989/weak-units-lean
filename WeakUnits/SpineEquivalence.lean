module
public import WeakUnits.StringsOverBase

@[expose] public section

/-! # Transporting the outer Segal test without identifying the two boundary spaces -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (StringDiagram SimpIso KanFibration KanObject TrivialFibration HEquiv Sub)
open Pasting.Over.Fields (Record)
variable {X Y : Pre (wreath C)} {R : Shape C} {U V₁ : Sub K} {i : Pasting.Below U V₁}
    {A : Boundary (restrict W.step X) Z} {S : Support C} {J : Columns R}

variable {c : Prop}

theorem Tests.ends_kan (g : Tests A S.wreathSystem c) (a : KanObject Z) : KanObject A.ends :=
  KanFibration.domain (firstKan A (g.kan _)) (KanFibration.domain (g.kan (pt C)) a)

theorem Tests.source (g : Tests A S.wreathSystem c) (x : C.Obj) :
    KanFibration (X.act (Strings.source x)) :=
  Bar.Diagram.NatMap.kan_seq (g.next.kan x) (firstKan A (g.kan _))

variable {L : Simp} {B : Boundary (restrict W.step Y) L} (f : Transform X Y)

theorem string_equiv (g : Good A S.wreathSystem) (d : Tests B S.wreathSystem c)
    (a : KanObject Z) (b : KanObject L) (w : ∀ x, HEquiv (f.val x)) (R : Shape C) :
    HEquiv (graphMap f R).map :=
  (graphMap f R).equiv (KanFibration.domain (g.kan (pt C)) a) (KanFibration.domain (d.kan (pt C)) b)
    (fun _ => g.tests.source _) (fun _ => d.source _) (w _) (fun _ => w _)

theorem square (A : Boundary (restrict W.step X) Z) (B : Boundary (restrict W.step Y) L)
    (R : Shape C) :
    ((A.spine R).map.thenMap (A.strings R).to).thenMap (graphMap f R).map =
      ((f.val R).thenMap (B.spine R).map).thenMap (B.strings R).to :=
  Pasting.Map.ext fun _ => StringDiagram.Entry.ext (fun _ => f.natural _ _)
    (fun _ => f.natural _ _)

theorem spinal_transfer (g : Good A S.wreathSystem) (d : Tests B S.wreathSystem c)
    (a : KanObject Z) (b : KanObject L) (w : ∀ x, HEquiv (f.val x)) (R : Shape C) :
    B.Spinal R := by
  have h := ((HEquiv.of_trivial (g.spinal R)).comp (.of_iso (A.strings R))).comp
    (string_equiv f g d a b w R)
  rw [square f A B R] at h
  intro K U V i
  exact (KanFibration.trivial_iff (d.spine_fibration R)).mpr (HEquiv.cancel_left (w R)
    (HEquiv.cancel_right (.of_iso (B.strings R)) h)) i
end
end Boundary
end Positive
end WeakUnits.Theta
