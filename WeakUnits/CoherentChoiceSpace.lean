module
public import WeakUnits.NaturalUnitTest
public import WeakUnits.ProductComponents
public import WeakUnits.AcyclicResolution
public import WeakUnits.MappingPathLifts

@[expose] public section

/-! # The space of choices for a natural factorization up to homotopy -/
namespace WeakUnits.Theta.Positive.RealizedProduct
open Pasting (Arrow HEquiv Homotopic)
open Pasting.Translation (hold evaluate flip cancel)
open Pasting.Coordinates (joint)
open Rect.Direct (component)
noncomputable section
variable {C : Cat} {X Y Z W : Pre C} {p : Transform W X} {q : Transform W Y}
open Pasting (Map Simp)
open Pasting.PathObject (path ev)
open Pasting.MappingPath (last)
open Pasting.Fillers (Acyclic acyclic_fibre)

/-- The fibre includes the comparison path, with its two endpoints
prescribed. Higher simplices are families with a common parameter. -/
def choices (u : Transform W X) (r : Transform W Z) : Simp :=
  (Pasting.Arc.fibre (last (u.into Z)) r.plain).toSimp

theorem acyclic {u : Transform W X} (r : Transform W Z)
    (e : ∀ i, HEquiv (u.val i)) (k : InjectiveFibrant Z) : Acyclic (choices u r) :=
  acyclic_fibre (Pasting.MappingPath.end_trivial (Entire.mapping_kan X k)
    (Entire.mapping_kan W k) (Entire.into_equiv e k)) _

def edgePath {K : Simp} (t : K.obj 1) : (path K).obj 0 where
  app a := K.act a.1 t
  natural u a := (K.comp u a.1 t).symm

def underlying {u : Transform W X} {r : Transform W Z} (z : (choices u r).obj 0) :
    Transform X Z := Transform.forget z.val.source

theorem witness (u : Transform W X) (r : Transform W Z) (k : InjectiveFibrant Z)
    (b : Transform X Z) (w : (W.maps Z).cls (u.thenMap b).plain = (W.maps Z).cls r.plain) :
    ∃ z : (choices u r).obj 0, underlying z = b := by
  obtain ⟨t,l,s⟩ := Pasting.Families.lift_eq (Entire.mapping_kan W k) w
  exact ⟨⟨⟨b.plain,edgePath t,l.symm⟩,s.trans ((W.maps Z).constant_zero _).symm⟩,rfl⟩

end
end WeakUnits.Theta.Positive.RealizedProduct
