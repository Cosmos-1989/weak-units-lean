module
public import WeakUnits.TruncatedComparisons

@[expose] public section

/-! # Diagrams of strict four-categories and their projections in each height -/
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
open Cells.Native.Levels
variable {D D' D'' : J.Obj → Four.{0}} {R : Target J (siteCat 4)}

structure StrictAction (D : J.Obj → Four.{0}) where
  res : ∀ {a b}, J.Hom a b → StrictMap (D b) (D a)
  one : ∀ a, res (J.one a) = StrictMap.ident (D a)
  mul : ∀ {a b c} (f : J.Hom a b) (g : J.Hom b c), res (J.mul f g) = (res g).seq (res f)

structure Projection (M : StrictAction D) (N : StrictAction D') where
  val : ∀ a, StrictMap (D a) (D' a)
  natural : ∀ {a b} (f : J.Hom a b), (M.res f).seq (val a) = (val b).seq (N.res f)

structure View (n : Nat) where
  nerve : Four.{0} → SetPre (siteCat n)
  map : ∀ {A B}, StrictMap A B → NatMap (nerve A) (nerve B)
  one : ∀ {A x} (v : (nerve A).obj x), (map (StrictMap.ident A)).app v = v
  mul : ∀ {A B C} (f : StrictMap A B) (g : StrictMap B C) {x} (v : (nerve A).obj x),
    (map (f.seq g)).app v = (map g).app ((map f).app v)

namespace View

variable (V : View n) {M : StrictAction D} {N : StrictAction D'}

def source (M : StrictAction D) : Source J (siteCat n) where
  obj a := V.nerve (D a)
  res f := V.map (M.res f)
  one s := by rw [M.one]; exact V.one s
  mul f g s := by rw [M.mul]; exact (V.mul _ _ s).symm

def proj (p : Projection M N) : SourceMap (V.source M) (V.source N) where
  val a := V.map (p.val a)
  natural f s := (V.mul (M.res f) (p.val _) s).symm.trans
    ((congrArg (fun q => (V.map q).app s) (p.natural f)).trans (V.mul _ _ s))

def act (M : StrictAction D) (P : ∀ i, Part (V.nerve (D i)))
    (h : ∀ {a b x} (f : J.Hom a b) {t : (V.nerve (D b)).obj x}, (P b).has t →
      (P a).has ((V.map (M.res f)).app t)) :
    Action J (fun a => V.nerve (D a)) P :=
  ⟨(V.source M).res,(V.source M).one,(V.source M).mul,h⟩

abbrev height₀ : View 0 := ⟨nerve₀,on₀,Levels.ident₀,Levels.seq₀⟩
abbrev height₁ : View 1 := ⟨nerve₁,on₁,Levels.ident₁,Levels.seq₁⟩
abbrev height₂ : View 2 := ⟨nerve₂,on₂,Levels.ident₂,Levels.seq₂⟩
abbrev height₃ : View 3 := ⟨nerve₃,on₃,Levels.ident₃,Levels.seq₃⟩
abbrev height₄ : View 4 := ⟨nerve₄,on₄,Levels.ident₄,Levels.seq₄⟩

end View

open View
structure Labelled (M : StrictAction D) (R : Target J (siteCat 4)) where
  label : (maps (height₄.source M) R).obj 0

namespace Labelled
variable {M : StrictAction D} {N : StrictAction D'} (b : Labelled N R)

def pull (p : Projection M N) : Labelled M R :=
  ⟨(project (height₄.proj p) R).app b.label⟩

abbrev mark (a : J.Obj) : AtThree.FullLabels (D' a) (R.obj a) := b.label.val a

def Covers : Prop := ∀ a, AtThree.Coverage (b.mark a)

end Labelled

end
end WeakUnits.Theta.Indexed
