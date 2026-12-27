module
public import WeakUnits.DiagramStrictSpan
public import WeakUnits.JointIndexFree

@[expose] public section

/-! # A simultaneous fibrant model for a diagram of complete targets -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section
variable {J : Category.{0,0}} {a b c : J.Obj}

abbrev CompleteDiagram (J : Category.{0,0}) := Ordinary.Fun J models.toCategory

namespace CompleteDiagram
variable (X Y : CompleteDiagram J)

abbrev source (X : CompleteDiagram J) (a : J.Obj) : Pre (theta 4) := (X.obj a).val
abbrev arrow (f : J.Hom a b) : Transform (X.source a) (X.source b) := X.map f

def pureMap {P Q : Pre (theta 4)} (f : Transform P Q) :
    Transform (restrictPure P) (restrictPure Q) :=
  Augmented.map ((Positive.arrow (site 4) f).pull (incl 4))

def pure : Target (opposite J) (siteCat 4) where
  obj a := restrictPure (X.source a)
  res f := pureMap (X.arrow f)
  one := by
    rintro a (_|x) n s
    · cases s
    exact congrArg (fun v : Transform (X.source a) (X.source a) => (v.val x.val).app s) (X.one a)
  mul := by
    rintro a b c (_|x) n i j s
    · cases s
    exact congrArg (fun v : Transform (X.source c) (X.source a) => (v.val x.val).app s)
      (X.mul j i).symm

abbrev packed := JointSite.bundle X.pure
abbrev fibrant := Row.fibrantModel X.packed

theorem kan : ∀ x, KanObject (X.packed.obj x)
  | none => Pasting.discrete_kan _
  | some (_,none) => Pasting.discrete_kan _
  | some (a,some x) => object_kan (X.obj a).property.1.fibrant.injective x.val

theorem inj : InjectiveFibrant X.fibrant := Row.replace_fibrant X.kan

abbrev target := JointSite.view X.fibrant

theorem target_fibrant (a : J.Obj) : InjectiveFibrant (X.target.obj a) :=
  JointSite.row_injective X.inj a

def present (a : J.Obj) : Presents (X.source a) (X.target.obj a) :=
  ⟨X.target_fibrant a,(JointSite.rows (Row.replace X.packed)).val a,
    fun t => Row.replace_equiv X.packed (JointSite.atPair a (Augmented.coord (region 4) t))⟩

def common : Common X.target :=
  Common.of_injective (JointSite.injective X.inj) X.source X.present
    (fun a => (X.obj a).property.1) (fun a => (X.obj a).property.2)

end CompleteDiagram

end
end WeakUnits.Theta.Indexed
