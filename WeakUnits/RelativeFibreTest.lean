module
public import WeakUnits.InitialFibreTest

@[expose] public section

/-! # A fibrewise equivalence over a Kan base is an equivalence of total spaces -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace MappingPath
open PathObject Track
variable {f : Map X Y} {g : Map A B} {r : Map C D}

open Arc (fibre)
variable (a : Map X A) (b : Map Y B)
    (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))

def retractLine (p : PartialMap V (obj g)) : PartialMap (line V) (obj g) where
  val t l := shorten (f := g) (p.val t.1 l) t.2
  natural u t l := congrArg (fun v => shorten (f := g) v (u.comp t.2)) (p.natural u t.1 l)

theorem final_by_fibres (l : KanFibration a) (k : KanFibration b)
    (c : ∀ x, HEquiv (Over.map a b h (x := x) (y := g.app x) rfl)) :
    TrivialFibration (finalMap a b h) := by
  let q := Fork.last b (last g)
  have u : KanFibration (finalMap a b h) := final_lift a b h l k
  have v : KanFibration q := right_kan k
  have w : Lifting.Qualified (finalMap a b h)
      (fun t => ∃ x, (sectionMap g).app x = q.app t) := by
    apply Lifting.by_fibres (P := fun z => ∃ x, (sectionMap g).app x = z) u v
    rintro z ⟨x,rfl⟩
    exact first_test a b h k x (c x)
  intro K U V i s t e
  suffices Lifting.Square (finalMap a b h) i t from this s e
  apply Lifting.slide u v (retractLine (t.post q))
    (PartialMap.ext fun x d => (shorten_end (f := g) _).symm)
  intro r j
  exact w i r (fun x d => ⟨_,(shorten_start (f := g) ((t.post q).val x d)).symm.trans
    (val_eq j x d).symm⟩)

theorem by_fibres (l : KanFibration a) (k : KanFibration b)
    (u : KanObject A) (v : KanObject B) (d : HEquiv g)
    (c : ∀ x, HEquiv (Over.map a b h (x := x) (y := g.app x) rfl)) :
    HEquiv f := by
  have i : HEquiv (sectionMap f) := HEquiv.cancel_right (.of_trivial (trivial f (k.domain v)))
    (show HEquiv (identity X) from ⟨identity X,.refl (identity X),.refl _⟩)
  have t : HEquiv (last f) := (HEquiv.of_trivial (final_by_fibres a b h l k c)).comp
    (.of_trivial (Fork.first_trivial (end_trivial u v d)))
  exact (factored f) ▸ i.comp t

end MappingPath
end WeakUnits.Pasting
