module
public import WeakUnits.LabelledSystemLocalization
public import WeakUnits.IntervalPositions
public import WeakUnits.IndexedSpaces

@[expose] public section

/-! # Spaces of object strings with simultaneous change of all entries -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

structure Space where
  val : Simp
  kan : KanObject val

def spaces : Relative.{1,0} where
  Obj := Space
  Hom S T := Map S.val T.val
  one _ := Pasting.identity _
  mul f g := f.thenMap g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak := HEquiv

theorem laws : Rezk.WeakLaws spaces where
  compose u v := HEquiv.comp u v
  cancel v w := HEquiv.cancel_right v w

theorem ids : Rezk.Kan.MG.Ids spaces := fun _ =>
  ⟨Pasting.identity _,.refl _,.refl _⟩

abbrev Power (S : Simp) (n : Nat) := Pasting.Families.pi (fun _ : Fin (n+1) => S)
abbrev Points (S : Simp) (n k : Nat) := Fin (n+1) → S.obj k

def select (S : Simp) (u : Arrow m n) : Map (Power S n) (Power S m) where
  app z i := z (atV u i)
  natural _ _ := rfl

def applyMap (n : Nat) (f : Map S T) : Map (Power S n) (Power T n) :=
  Pasting.Families.map (fun _ => f)

def strings (C : Cat) (S : Simp) : Pre (delta C) where
  obj a := Power S a.1
  act f := select S f.1
  ident _ := rfl
  comp _ _ _ := rfl

def send (C : Cat) (f : Map S T) : Transform (strings C S) (strings C T) where
  val a := applyMap a.1 f
  natural _ _ := rfl

def tuples (C : Cat) : Bases spaces (delta C) where
  obj S := strings C S.val
  map f := send C f
  one _ := rfl
  mul _ _ := rfl

theorem power_kan (S : Space) (n : Nat) : KanObject (Power S.val n) :=
  Pasting.Families.kan fun _ => S.kan

theorem power_equiv {S T : Space} {f : Map S.val T.val} (h : HEquiv f) (n : Nat) :
    HEquiv (applyMap n f) :=
  Pasting.Families.equiv (fun _ => h) (fun _ => S.kan) (fun _ => T.kan)

abbrev Bundle (C : Cat) := Family (tuples C)
abbrev Diagram (C : Cat) := Labels.System (tuples C)

def sections (C : Cat) := Labels.valuesOf (tuples C)
def total (C : Cat) := Labels.familyOf (tuples C)

theorem comparison (C : Cat) :
    Theta.Direct.Grid.Global (sections C) (total C) :=
  Labels.label_comparison (tuples C) ids

theorem localization (C : Cat) :
    LocalizedInverses (sections C) (total C) :=
  Labels.labelled_localization (tuples C) laws ids

end
end WeakUnits.Theta.Positive.Rect.Algebra
