module
public import WeakUnits.RowModelSums
public import WeakUnits.RowModelProjections
public import WeakUnits.NativeMarkedTable

@[expose] public section

/-! # The outer semisimplicial diagram of lower-dimensional strict models -/
namespace WeakUnits.Cells.Native.ModelFor.Rows
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
open Rect.Prolong.Tables (entry flags MarkedTable Names Face sub)
open Row (ord)
noncomputable section
variable {n l m k : Nat} {I J : Type} {P : J → Space (site n)}
    {A : ∀ i, Marking (globes n) (P i)} {q : I → I → J}
    (D : MarkedTable A q) (U : ∀ i, ModelFor (A i))
abbrev marks (A : ∀ i, Marking (globes n) (P i)) (q : I → I → J) (m : Nat) :=
  Assembly.marks (fun z : Names I m => flags A q z)

def restrict (u : Face l m) : Marking.Hom (marks A q m) (marks A q l) where
  map := {
    val := fun t => ⟨fun x => ⟨sub x.1 u,((D.cut u x.1).map.val t).app x.2⟩,fun g x =>
      congrArg (Sigma.mk (sub x.1 u)) (((D.cut u x.1).map.val t).natural g x.2)⟩
    natural := fun g h x => congrArg (Sigma.mk (sub x.1 u)) ((D.cut u x.1).map.natural g h x.2) }
  keep i x e := (D.cut u x.1).keep i x.2 e

theorem restrict_id (m : Nat) :
    restrict D (ord.one m) = Marking.Hom.unit (marks A q m) := by
  apply Marking.Hom.ext
  apply Mor.ext
  rintro t d ⟨z,x⟩
  exact congrArg (Sigma.mk z) (congrArg (fun p => (Marking.Hom.map p |>.val t).app (m := d) x)
    (D.ident z))

theorem restrict_comp (u : Face l m) (v : Face m k) :
    (restrict D v).seq (restrict D u) = restrict D (ord.mul u v) := by
  apply Marking.Hom.ext
  apply Mor.ext
  rintro t d ⟨z,x⟩
  exact congrArg (Sigma.mk (sub z (ord.mul u v))) (congrArg
    (fun p => (Marking.Hom.map p |>.val t).app (m := d) x) (D.comp u v z))

def piece (q : I → I → J) (U : ∀ i, ModelFor (A i)) (z : Names I m) : ModelFor (flags A q z) :=
  tuple (fun j => A (entry q z j)) (fun j => U (entry q z j))

def row (q : I → I → J) (U : ∀ i, ModelFor (A i)) (m : Nat) : ModelFor (marks A q m) :=
  sum (fun z : Names I m => piece q U z)

def face (u : Face l m) : Arrow (row q U m).obj (row q U l).obj :=
  map (row q U m) (row q U l) (restrict D u)

theorem face_id (m : Nat) : face D U (ord.one m) = Globular.Arrow.id (row q U m).obj :=
  (congrArg (map (row q U m) (row q U m)) (restrict_id D m)).trans (map_id _)

theorem face_comp (u : Face l m) (v : Face m k) :
    (face D U v).seq (face D U u) = face D U (ord.mul u v) :=
  (map_comp _ _ _ _ _).trans (congrArg (map (row q U k) (row q U l)) (restrict_comp D u v))

end
end WeakUnits.Cells.Native.ModelFor.Rows
