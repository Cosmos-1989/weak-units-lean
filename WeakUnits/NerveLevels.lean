module
public import WeakUnits.IndexedAction
public import WeakUnits.NativeFunctor

@[expose] public section

/-! # The functorial pure nerve at each height of a strict four-category -/
namespace WeakUnits.Cells.Native.Levels
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Collapse
open Diagram FreeSource Plane Plane.Comparison
noncomputable section
variable {A B C : Four.{0}} {n : Nat} {R : Pre (siteCat 4)}

abbrev zero (A : Four.{0}) := constant (objects A.O) (site 0)
abbrev first (A : Four.{0}) : System initial (site 1) :=
  grow (by decide) (constant A.one (site 0))
abbrev second (A : Four.{0}) : System initial (site 2) :=
  grow (by decide) (grow (by decide) (constant A.two (site 0)))

abbrev nerve₀ (A : Four.{0}) := pureNerve (zero A)
abbrev nerve₁ (A : Four.{0}) := pureNerve (first A)
abbrev nerve₂ (A : Four.{0}) := pureNerve (second A)
abbrev nerve₃ (A : Four.{0}) := pureNerve (AtThree.all A)
abbrev nerve₄ (A : Four.{0}) := pureNerve (FourNerve.all A)

variable (f : StrictMap A B) (g : StrictMap B C)

def diagram₀ : Native.Map (FaceMap.ident _) (zero A) (zero B) := constMap (onObjects f.obj) _

def diagram₁ : Native.Map (FaceMap.ident _) (first A) (first B) :=
  Native.String.extendMap (p := onObjects f.obj) (constMap f.one _) (by decide)

def diagram₂ : Native.Map (FaceMap.ident _) (second A) (second B) :=
  Native.String.extendMap (p := onObjects f.obj)
    (Native.String.extendMap (p := f.one) (constMap f.two _) (by decide)) (by decide)

def diagram₃ : Native.Map (FaceMap.ident _) (AtThree.all A) (AtThree.all B) :=
  Native.String.extendMap (p := onObjects f.obj) (Native.String.extendMap (p := f.one)
    (Native.String.extendMap (p := f.two) (constMap f.three _) (by decide)) (by decide)) (by decide)

abbrev on₀ : NatMap (nerve₀ A) (nerve₀ B) := Transfer.nerve (diagram₀ f)

theorem ident₀ {x} (v : (nerve₀ A).obj x) : (on₀ (StrictMap.ident A)).app v = v := by
  cases x with
  | none => cases v
  | some => rfl

theorem seq₀ {x} (v : (nerve₀ A).obj x) :
    (on₀ (f.seq g)).app v = (on₀ g).app ((on₀ f).app v) := by
  cases x with
  | none => cases v
  | some => rfl

abbrev on₁ : NatMap (nerve₁ A) (nerve₁ B) := Transfer.nerve (diagram₁ f)

theorem ident₁ {x} (v : (nerve₁ A).obj x) : (on₁ (StrictMap.ident A)).app v = v := by
  cases x with
  | none => cases v
  | some => rfl

theorem seq₁ {x} (v : (nerve₁ A).obj x) :
    (on₁ (f.seq g)).app v = (on₁ g).app ((on₁ f).app v) := by
  cases x with
  | none => cases v
  | some => rfl

abbrev on₂ : NatMap (nerve₂ A) (nerve₂ B) := Transfer.nerve (diagram₂ f)

theorem ident₂ {x} (v : (nerve₂ A).obj x) : (on₂ (StrictMap.ident A)).app v = v := by
  cases x with
  | none => cases v
  | some => rfl

theorem seq₂ {x} (v : (nerve₂ A).obj x) :
    (on₂ (f.seq g)).app v = (on₂ g).app ((on₂ f).app v) := by
  cases x with
  | none => cases v
  | some => rfl

abbrev on₃ : NatMap (nerve₃ A) (nerve₃ B) := Transfer.nerve (diagram₃ f)

theorem ident₃ {x} (v : (nerve₃ A).obj x) : (on₃ (StrictMap.ident A)).app v = v := by
  cases x with
  | none => cases v
  | some => rfl

theorem seq₃ {x} (v : (nerve₃ A).obj x) :
    (on₃ (f.seq g)).app v = (on₃ g).app ((on₃ f).app v) := by
  cases x with
  | none => cases v
  | some => rfl

abbrev on₄ : NatMap (nerve₄ A) (nerve₄ B) := Transfer.nerve (FourNerve.onAll f)

theorem ident₄ {x} (v : (nerve₄ A).obj x) : (on₄ (StrictMap.ident A)).app v = v := by
  cases x with
  | none => cases v
  | some => rfl

theorem seq₄ {x} (v : (nerve₄ A).obj x) :
    (on₄ (f.seq g)).app v = (on₄ g).app ((on₄ f).app v) := by
  cases x with
  | none => cases v
  | some => rfl

end
end WeakUnits.Cells.Native.Levels
