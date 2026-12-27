module
public import WeakUnits.NerveInclusions

@[expose] public section

/-! # Strict comparisons on truncated sources and their height-two interpretation -/
namespace WeakUnits.Cells.Native.Levels
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Collapse
open Diagram FreeSource Plane Plane.Comparison
noncomputable section
variable {A B C : Four.{0}} {n : Nat} {R : Pre (siteCat 4)}

abbrev low₀ (R : Pre (siteCat 4)) := Lower.restrict (Presents.lower₁ R)

variable (l : AtThree.FullLabels A R)

abbrev lab₄ := l
abbrev lab₃ := AtThree.truncate l
abbrev lab₂ := Moving.onBase (lab₃ l) (step₂ A)
abbrev lab₁ := Moving.onBase (lab₂ l) (step₁ A)
abbrev lab₀ := Moving.onBase (lab₁ l) (step₀ A)

variable {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}

def blank {B : Type} {d : Nat} (S : Signature B d) : Layer S where
  X _ := Empty
  op _ t _ := nomatch t
  laws := ⟨fun _ _ _ _ t => (nomatch t),fun _ _ _ _ _ _ _ t => nomatch t⟩

abbrev onObjectsOnly (O : Type) : Four.{0} :=
  ⟨O,blank _,blank _,blank _,blank _⟩

abbrev free₁ (E : (objects O).Ends → Type) : Four.{0} :=
  ⟨O,PathCode.paths E,blank _,blank _,blank _⟩

abbrev free₂ (G : (PathCode.paths E).Ends → Type) : Four.{0} :=
  ⟨O,PathCode.paths E,free _ G,blank _,blank _⟩

abbrev free₃ {G : (PathCode.paths E).Ends → Type} (K : (free (PathCode.paths E).next G).Ends → Type) :
    Four.{0} :=
  ⟨O,PathCode.paths E,free _ G,free _ K,blank _⟩

def input (f : StrictMap (free₂ G) A) : StrictInput G R :=
  ⟨⟨A,f.obj,f.one,l⟩,f.two⟩

theorem value {x} (f : StrictMap (free₂ G) A)
    (t : (nerve₂ (free₂ G)).obj x) :
    (lab₂ l).app ((on₂ f).app t) = (input l f).map.app t := by
  cases x with
  | none => cases t
  | some => rfl

end
end WeakUnits.Cells.Native.Levels
