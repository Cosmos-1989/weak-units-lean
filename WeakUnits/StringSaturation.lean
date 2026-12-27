module
public import WeakUnits.StringEquivalence
public import WeakUnits.SaturatedComparison
public import WeakUnits.SaturationEquivalence

@[expose] public section

/-! # Recognizing the derived image of a string map column by column -/
namespace WeakUnits.Pasting.StringDiagram.Hom
open ComponentsOf (Closed saturated fibration inject_of_closed equivalent_range)
open Degeneracy (inject)
variable {r n : Nat} {P Q : StringDiagram r} (f : Hom P Q)

def subgraph : StringDiagram r where
  points := Q.points
  edge i := (f.arrow i).saturation.toSimp
  src i := (f.arrow i).saturation.incl.thenMap (Q.src i)
  dst i := (f.arrow i).saturation.incl.thenMap (Q.dst i)

def intoSubgraph : Hom P f.subgraph where
  base := f.base
  arrow i := inject (f.arrow i)
  left := f.left
  right := f.right

def allColumns : Sub Q.strings where
  has t := ∀ i, (f.arrow i).saturation.has (t.column i)
  stable u _ h i := (f.arrow i).saturation.stable u (h i)

theorem columns_closed : Closed f.allColumns := by
  intro n m x y h s i
  exact saturated (f.arrow i)
    (((Q.column i).quotient_natural x).trans
      ((congrArg (Q.column i).components h).trans ((Q.column i).quotient_natural y).symm)) (s i)

def packColumns : SimpIso f.subgraph.strings f.allColumns.toSimp where
  to := {
    app := fun x =>
      ⟨⟨x.vertex,fun i => (x.column i).val,x.left,x.right⟩,fun i => (x.column i).property⟩
    natural := fun _ _ => rfl }
  inv := {
    app := fun x => ⟨x.val.vertex,fun i => ⟨_,x.property i⟩,x.val.left,x.val.right⟩
    natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

abbrev intoColumns := f.intoSubgraph.map.thenMap f.packColumns.to

theorem into_equiv (p : KanObject P.points) (q : KanObject Q.points)
    (l : ∀ i, KanFibration (P.src i)) (k : ∀ i, KanFibration (Q.src i))
    (e : HEquiv f.base) (d : ∀ i, HEquiv (inject (f.arrow i))) :
    HEquiv f.intoColumns :=
  (f.intoSubgraph.equiv p q l (fun i => fibration (saturated _) (k i)) e d).comp
    (HEquiv.of_iso f.packColumns)

theorem saturated_map (p : KanObject P.points) (q : KanObject Q.points)
    (l : ∀ i, KanFibration (P.src i)) (k : ∀ i, KanFibration (Q.src i))
    (e : HEquiv f.base) (d : ∀ i, HEquiv (inject (f.arrow i))) :
    HEquiv (inject f.map) :=
  inject_of_closed f.columns_closed f.intoColumns (fun _ => rfl) (f.into_equiv p q l k e d)

theorem columns_iff (p : KanObject P.points) (q : KanObject Q.points)
    (l : ∀ i, KanFibration (P.src i)) (k : ∀ i, KanFibration (Q.src i))
    (e : HEquiv f.base) (d : ∀ i, HEquiv (inject (f.arrow i)))
    (x : Q.strings.obj n) :
    f.map.saturation.has x ↔ ∀ i, (f.arrow i).saturation.has (x.column i) := by
  rw [equivalent_range (f := f.map) f.columns_closed f.intoColumns (fun _ => rfl)
    (f.into_equiv p q l k e d)]
  exact Iff.rfl

end WeakUnits.Pasting.StringDiagram.Hom
