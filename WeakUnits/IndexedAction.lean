module
public import WeakUnits.IndexedLower
public import WeakUnits.NativePathComparison

@[expose] public section

/-! # Natural paths for families of free sources in degrees one and three -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison

structure Action (J : Category.{0,0}) {C : Cat}
    (P : J.Obj → SetPre C) (G : ∀ a, Part (P a)) where
  res : ∀ {a b}, J.Hom a b → NatMap (P b) (P a)
  one : ∀ {a x} (s : (P a).obj x), (res (J.one a)).app s = s
  mul : ∀ {a b c x} (i : J.Hom a b) (j : J.Hom b c) (s : (P c).obj x),
    (res i).app ((res j).app s) = (res (J.mul i j)).app s
  stable : ∀ {a b x} (i : J.Hom a b) {s : (P b).obj x}, (G b).has s →
    (G a).has ((res i).app s)

namespace Action
variable {P : J.Obj → SetPre C} {G : ∀ a, Part (P a)} (D : Action J P G)

def total : Source J C := ⟨P,D.res,D.one,D.mul⟩
def parts : Parts D.total := ⟨G,D.stable⟩
abbrev seeds := D.parts.source
abbrev embed := D.parts.inclusion

def Extends (e : Fin 2 → (maps D.total T).obj 0) (g : (maps D.seeds T).obj 1) : Prop :=
  (∃ q : (maps D.total T).obj 1, (∀ j, atEnd q j = e j) ∧ (project D.embed T).app q = g) ∧
    Nonempty (Pasting.Contraction (terminate (Extensions (project D.embed T) e g)))

end Action

/-- Each object of a common diagram presents a complete target. No
    compatibility of choices of presentations is needed here. -/
structure Common (R : Target J (siteCat 4)) where
  split : R.Splitting
  model : J.Obj → Pre (theta 4)
  presents : ∀ a, Presents (model a) (R.obj a)
  complete : ∀ a, Outer.CompleteSegal (model a)
  top : ∀ a, Rect.Multi.Top (model a)

namespace Common
variable {R : Target J (siteCat 4)} (H : Common R) {O : J.Obj → Type}
    {U : ∀ a, Layer (objects (O a)).next} {V : ∀ a, Layer (U a).next}

def of_injective (h : Injective R) (X : J.Obj → Pre (theta 4))
    (p : ∀ i, Presents (X i) (R.obj i)) (k : ∀ i, Outer.CompleteSegal (X i))
    (z : ∀ i, Rect.Multi.Top (X i)) : Common R :=
  ⟨Classical.choice (Target.splits h),X,p,k,z⟩

include H

theorem paths (E : ∀ a, (objects (O a)).Ends → Type)
    (D : Action J (fun a => pureNerve (FreeSource.one (E a))) (fun a => (letters₁ (E a)).core))
    (e : Fin 2 → (maps D.total R.at₁).obj 0) (g : (maps D.seeds R.at₁).obj 1)
    (u : ∀ j, (project D.embed R.at₁).app (e j) = atEnd g j) :
    D.Extends e g := by
  apply D.parts.extend_split e g H.split.lower.lower.lower u
  intro a b f
  exact PathCode.native_paths (E := E b)
    ((H.presents a).degree₁ (H.complete a) (H.top a)).fibrant _

theorem volumes (G : ∀ a, (V a).Ends → Type)
    (D : Action J (fun a => pureNerve (three (G a))) (fun a => (letters₃ (G a)).core))
    (e : Fin 2 → (maps D.total R.at₃).obj 0) (g : (maps D.seeds R.at₃).obj 1)
    (u : ∀ j, (project D.embed R.at₃).app (e j) = atEnd g j) :
    D.Extends e g := by
  apply D.parts.extend_split e g H.split.lower u
  intro a b f
  exact (letters₃ (G b)).on_all ((H.presents a).degree₃ (H.complete a) (H.top a)) _

end Common

end
end WeakUnits.Theta.Indexed
