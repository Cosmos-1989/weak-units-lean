module
public import WeakUnits.FibreCoordinates

@[expose] public section

/-! # Transporting a fibre coordinate across a commuting square -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Coordinates
open Arc (fibre)

variable {p : Map X A} {q : Map Y B} {f : Map X Y} {g : Map A B}
    (h : ∀ {n} (x : X.obj n), q.app (f.app x) = g.app (p.app x))

include h in
theorem cartesian {r : Map Y Z} (s : Gives q r) (t : Gives p (f.thenMap r)) :
    Over.Cartesian p q h :=
  fun a => HEquiv.cancel_right (s (g.app a)) (t a)

include h in
theorem change {r : Map Y Z} {s : Map Y D} (u : Gives q r) (v : Gives q s)
    (w : Gives p (f.thenMap r)) : Gives p (f.thenMap s) :=
  fun a => (cartesian h u w a).comp (v _)

theorem identity (K : Simp) : HEquiv (Pasting.identity K) := ⟨Pasting.identity _,.refl _,.refl _⟩

theorem combine {r : Map X Z} (l : KanFibration p) (k : KanObject A) (u : KanObject Z)
    (s : Gives p r) (e : HEquiv g) (v : KanObject B) :
    HEquiv (joint (p.thenMap g) r) := by
  have m : ∀ {n} (t : X.obj n), (base B Z).app ((joint (p.thenMap g) r).app t) =
      g.app (p.app t) := fun _ => rfl
  apply MappingPath.by_fibres p _ m l (base_kan _ u) k v e
  exact fun a => HEquiv.cancel_right (HEquiv.of_iso (extract Z (g.app a))) (s a)

def swap (A B : Simp) : SimpIso (times A B) (times B A) :=
  ⟨⟨fun t => t.swap,fun _ _ => rfl⟩,⟨fun t => t.swap,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem opposite {r : Map X Z} (a : HEquiv (joint p r)) : HEquiv (joint r p) :=
  a.comp (HEquiv.of_iso (swap A Z))

end Coordinates
end WeakUnits.Pasting
