module
public import WeakUnits.MapsOnFibres

@[expose] public section

/-! # Pointwise homotopy equivalences induce equivalences of strict Kan fibres -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Over
open Arc (fibre)
variable {f : Map X Y} {g : Map A B} (a : Map X A) (b : Map Y B)
  (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))
  {x : A.obj 0} {y : B.obj 0} (w : g.app x = y)

open MappingPath

theorem equiv (l : KanFibration a) (k : KanFibration b)
    (u : KanObject A) (v : KanObject B) (e : HEquiv f) (d : HEquiv g) :
    HEquiv (map a b h w) := by
  let c := induced a b h
  let z := (sectionMap g).app x
  let s := map (f := sectionMap f) (g := sectionMap g) a c (MappingPath.natural a b h)
    (show (sectionMap g).app x = z from rfl)
  let p := map (f := first f) (g := first g) c a (fun _ => rfl)
    (show (first g).app z = x from rfl)
  let q := map (f := last f) (g := last g) c b (fun _ => rfl)
    (show (last g).app z = y from (B.ident _).trans w)
  have i : HEquiv p := .of_trivial (Over.trivial _ _ _ _ (init_lift a b h k))
  have j : HEquiv q := .of_trivial (Over.trivial _ _ _ _ (final_trivial a b h l k u v e d))
  have m : HEquiv s := .cancel_right i
    (show HEquiv (identity (fibre a x).toSimp) from ⟨identity _,.refl _,.refl _⟩)
  have eq : s.thenMap q = map a b h w := Map.ext fun t => Subtype.ext (Y.ident _)
  exact eq ▸ m.comp j

end Over
end WeakUnits.Pasting
