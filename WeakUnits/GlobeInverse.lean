module
public import WeakUnits.FourWitnesses
public import WeakUnits.CompleteHoms

@[expose] public section

/-! # Invertibility at every iterated globe and its finite witnesses -/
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

open SmallObject
open Entire.Generated (Presentation Request Hit)
open Transport (Four)
open Disks (pair globes)
namespace GlobeInverse
variable {T Y : Pre (theta n)} {R : Simp} {B : Boundary (restrict (site n) T) Z}

abbrev Vertex (T : Pre (theta n)) (i : Fin n) := (T.obj (pair n i).high).obj 0

def Has : ∀ (n : Nat) (T : Pre (theta n)) {Z : Simp},
    Boundary (restrict (site n) T) Z → ∀ i : Fin n, Vertex T i → Prop
  | 0, _, _, _, i => Fin.elim0 i
  | n+1, T, _, B, i => Fin.cases
      (motive := fun i => Vertex T i → Prop)
      (Invertible (W := site n) (X := T) B)
      (fun j => Has n (under T) (suspended (W := site n) B) j) i

theorem send (p : Transform T Y) (L : Boundary (restrict (site n) Y) R)
    (i : Fin n) (x : Vertex T i) (h : Has n T B i x) :
    Has n Y L i ((p.val _).app x) := by
  induction n generalizing R Z with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact Transport.invertible (C := theta n) (W := site n) (A := B) p L h
    | succ i => exact ih (T := under T) (Y := under Y) (B := B.suspended) (Transport.underMap p) L.suspended i x h

theorem saturated (k : Total n T B) (i : Fin n) (x : Vertex T i) (h : Has n T B i x) :
    (T.act (pair n i).down).saturation.has x := by
  induction n generalizing Z with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact k.first.contains x h
    | succ i => exact ih k.next i x h

def Contains (T : Pre (theta n)) (B : Boundary (restrict (site n) T) Z) :=
  ∀ i : Fin n, ∀ x : Vertex T i, Has n T B i x → (T.act (pair n i).down).saturation.has x

theorem total (g : Disks.Complete T) (l : Contains T B) : Total n T B := by
  induction n generalizing Z with
  | zero => trivial
  | succ n ih =>
    exact ⟨⟨g 0,l 0⟩,ih (fun i => g i.succ) (fun i => l i.succ)⟩

def upRequest {Y : Pre (wreath C)} (q : Request (under Y)) : Request Y :=
  ⟨susp q.shape,q.dim,q.val⟩

theorem finite (k : B.Good (Support.thetaSystem n))
    (i : Fin n) (x : Vertex T i) (h : Has n T B i x) :
    ∃ D : Four T, ∀ {Y : Pre (theta n)} {R : Simp}
      (L : Boundary (restrict (site n) Y) R) (p : Transform Y T), Mono p →
      (∀ j, Hit p (D j)) → ∃ y, Has n Y L i y ∧ (p.val _).app y = x := by
  induction n generalizing Z with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      exact Transport.finite (C := theta n) (W := site n) (A := B) (f := x) h
        (Good.endpoints k _)
    | succ i =>
      obtain ⟨D,l⟩ := ih k.next i x h
      refine ⟨fun j => upRequest (C := theta n) (Y := T) (D j),?_⟩
      intro Y R L p m w
      exact l (Y := under Y) L.suspended (Transport.underMap p) (fun x n => m (susp x) n) w

end GlobeInverse
end
end Outer

end Positive
end WeakUnits.Theta
