module
public import WeakUnits.FreeVertices

@[expose] public section

/-! # Nonidentity paths and full sides tested by strict three-functors -/
namespace WeakUnits.StrictTower.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting.Computad Rewriting.Computad.HorizontalScreen
noncomputable section
variable {O E I J : Type}
variable {L H T : Three.Obj} {D : Points O}

variable (D : Points O) (l : Three.Hom D.obj L) (m : Three.Hom L H)

def Positive (b : I → Bool → Cell disk₁ L) : Prop :=
  (∀ i e, Three.mul (test.on (faces₁.face e)) (b i false) =
    Three.mul (test.on (faces₁.face e)) (b i true)) ∧
  ∀ i e, ¬ ∃ u : Cell disk₁ D.obj, Three.mul u l = b i e

abbrev tripleShape : (theta 4).Obj := GlobularTest.columnRow (disk 3 1) 3

/-- A side uses a box. In any factorization into three columns, a middle
column coming from the path category must already come from a vertex. -/
def Full (p : Cell disk₂ H) : Prop :=
  (¬ ∃ t : Cell disk₂ L, Three.mul t m = p) ∧
  ∀ u : Cell tripleShape H, Three.mul (test.on row.total) u = p →
    ∀ t : Cell disk₂ L, Three.mul t m = Three.mul (test.on row.middle) u →
      ∃ v : Cell disk₂ D.obj, Three.mul v l = t

def Admissible (c : J → Bool → Cell disk₂ H) : Prop :=
  (∀ i e, Three.mul (test.on (faces₂.face e)) (c i false) =
    Three.mul (test.on (faces₂.face e)) (c i true)) ∧ ∀ i e, Full D l m (c i e)

theorem old_iff {x : (theta 4).Obj} (t : Cell x L) :
    (∃ u : Cell x D.obj, Three.mul u l = t) ↔
    ∃ a : O, (D.start l).app (x := x) a = t := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨D.chart.inv.app u,congrArg (test.map l).app (D.chart.right u)⟩
  rintro ⟨a,rfl⟩
  exact ⟨D.chart.to.app a,rfl⟩

theorem positive_iff (b : I → Bool → Cell disk₁ L) :
    Positive D l b ↔ GlobularTest.Positive faces₁ (D.start l) b :=
  and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun e =>
    not_congr (old_iff D l (b i e)))

theorem full_iff (p : Cell disk₂ H) :
    Full D l m p ↔ row.Full (D.start l) (test.map m) p :=
  and_congr Iff.rfl (forall_congr' fun _ => imp_congr Iff.rfl
    (forall_congr' fun t => imp_congr Iff.rfl (old_iff D l t)))

theorem admissible_iff (c : J → Bool → Cell disk₂ H) :
    Admissible D l m c ↔ GlobularTest.Admissible row faces₂ (D.start l) (test.map m) c :=
  and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun e => full_iff D l m (c i e))

end
end WeakUnits.StrictTower.Computad
