module
public import WeakUnits.BranchComparison

@[expose] public section

/-! # A substitution on generators acts on all labelled pure diagrams -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band
variable {G K L : U.Ends → Type}

namespace Transfer
variable {n : Nat} {N M : System initial.{0} (site n)} (F : Native.Map (FaceMap.ident _) N M)

def apply : ∀ {x}, (pureNerve N).obj x → (pureNerve M).obj x
  | none,t => nomatch t
  | some x,t => (F.atShape x.val).val PUnit.unit t

def nerve : Site.NatMap (pureNerve N) (pureNerve M) where
  app := apply F
  natural := by
    rintro (_|x) (_|y) g s
    · cases s
    · cases g
    · cases s
    exact F.natural _ g.property s

end Transfer

structure Subst (G K : U.Ends → Type) where
  image : ∀ w, G w → (free U.next K).X w

namespace Subst
variable (f : Subst G K) {x y z : Tile G}

def rename (f : ∀ w, G w → K w) : Subst G K :=
  ⟨fun w g => includeGen U.next (f w g)⟩

def act (x : Tile G) : Tile K :=
  ⟨x.wall,extension (free U.next K) f.image x.wall x.val⟩

theorem symbol {w} (g : G w) : f.act (Tile.symbol g) = ⟨w,f.image w g⟩ := rfl

theorem products (p : Product (free U.next G) i x y z) :
    Product (free U.next K) i (f.act x) (f.act y) (f.act z) := by
  cases p with
  | join h a b =>
    unfold act
    simp only [(free_extension _ f.image).1 h]
    exact .join h _ _

def baseMap : Native.Map (Step.ident U).next (last G) (last K) :=
  constMap ⟨extension (free U.next K) f.image,(free_extension _ f.image).1⟩ (site 0)

def bandMap : Native.Map (Step.ident (objects O)).next (vertical G) (vertical K) :=
  Native.String.extendMap (p := Step.ident U) f.baseMap (by decide)

def system : Native.Map (FaceMap.ident _) (two G) (two K) :=
  Native.String.extendMap (p := Step.ident (objects O)) f.bandMap (by decide)

def nerve := Transfer.nerve f.system

abbrev word (p : Alphabet.Word (two G)) : Alphabet.Word (two K) := f.nerve.app p

theorem disk (p : Alphabet.Word (two G)) : Panel.readDisk (f.word p) = f.act (Panel.readDisk p) := rfl

end Subst

end
end WeakUnits.Cells.Plane
