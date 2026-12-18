module
public import WeakUnits.StringLifting

@[expose] public section

/-! # Homotopy invariance of composable strings over varying object spaces -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

variable {r : Nat}

namespace StringDiagram
variable {P Q R : StringDiagram r}

namespace Hom
open MappingPath
variable (f : Hom P Q)

def paths : StringDiagram r where
  points := obj f.base
  edge i := obj (f.arrow i)
  src i := induced (P.src i) (Q.src i) (f.left i)
  dst i := induced (P.dst i) (Q.dst i) (f.right i)

def fromPath : Hom f.paths P where
  base := first f.base
  arrow i := first (f.arrow i)
  left _ _ := rfl
  right _ _ := rfl

def toPath : Hom P f.paths where
  base := sectionMap f.base
  arrow i := sectionMap (f.arrow i)
  left i := MappingPath.natural _ _ (f.left i)
  right i := MappingPath.natural _ _ (f.right i)

def finish : Hom f.paths Q where
  base := last f.base
  arrow i := last (f.arrow i)
  left _ _ := rfl
  right _ _ := rfl

theorem factor : f.toPath.map.thenMap f.finish.map = f.map :=
  Map.ext fun _ => Entry.ext (fun _ => Q.points.ident _) (fun i => (Q.edge i).ident _)

theorem equiv (p : KanObject P.points) (q : KanObject Q.points)
    (l : ∀ i, KanFibration (P.src i)) (k : ∀ i, KanFibration (Q.src i))
    (e : HEquiv f.base) (d : ∀ i, HEquiv (f.arrow i)) : HEquiv f.map := by
  have x : HEquiv f.fromPath.map :=
    .of_trivial (f.fromPath.trivial (MappingPath.trivial _ q)
      (fun i => init_lift _ _ (f.left i) (k i)))
  have y : HEquiv f.finish.map :=
    .of_trivial (f.finish.trivial (end_trivial p q e)
      (fun i => final_trivial _ _ (f.left i) (l i) (k i) p q (d i) e))
  have z : HEquiv f.toPath.map := HEquiv.cancel_right x
    (show HEquiv (identity P.strings) from ⟨identity _,.refl _,.refl _⟩)
  rw [← f.factor]
  exact z.comp y

end Hom

end StringDiagram
end WeakUnits.Pasting
