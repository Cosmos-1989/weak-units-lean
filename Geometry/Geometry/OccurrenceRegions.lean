module
public import Geometry.OccurrenceSums
public import Mathlib.Order.Sigma

@[expose] public section

/-! # Order decomposition over a dependent family of visited slots -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}

variable {I : Type} {b₀ : I → C} {S : I → Prop} {m : (I → C) → C}

namespace Regions
variable (r : K.Regions a b₀ S m)

def enter (i : I) (h : S i) : Events K (b₀ i) ↪o Events K a :=
  OrderEmbedding.ofMapLEIff (fun x => ⟨r.name i h x.name⟩) (by
    intro x y
    rw [le_iff_eq_or_lt,le_iff_eq_or_lt]
    refine or_congr ⟨fun u => ?_,fun u => u ▸ rfl⟩ (r.order i h x.name y.name)
    exact (names _ _).injective (r.inj i h (congrArg Events.name u)))

abbrev Bundle (K : Book M) (b₀ : I → C) (S : I → Prop) :=
  Σ i : Subtype S, Events K (b₀ i.val)

def total (t : Bundle K b₀ S) : Events K a := enter r t.1.val t.1.property t.2

theorem total_bijective : Function.Bijective (total r) := by
  constructor
  · rintro ⟨⟨i,u⟩,x⟩ ⟨⟨j,v⟩,y⟩ e
    have s := r.separate (h := u) (k := v) x.name y.name (congrArg Events.name e)
    subst j
    exact congrArg (Sigma.mk (β := fun k : Subtype S => Events K (b₀ k.val)) ⟨i,u⟩)
      ((enter r i u).injective e)
  · intro z
    obtain ⟨i,h,x,g⟩ := r.full z.name
    exact ⟨⟨⟨i,h⟩,⟨x⟩⟩,(names K a).injective g⟩

theorem total_order (x y : Bundle K b₀ S) : total r x ≤ total r y ↔ x ≤ y := by
  rcases x with ⟨⟨i,u⟩,x⟩
  rcases y with ⟨⟨j,v⟩,y⟩
  by_cases e : i = j
  · subst j
    rw [Sigma.mk_le_mk_iff]
    exact (enter r i u).le_iff_le
  refine iff_of_false ?_ (fun t => e (congrArg Subtype.val (Sigma.le_def.mp t).choose))
  rintro (g|g)
  · exact e (r.separate (h := u) (k := v) x.name y.name (congrArg Events.name g))
  exact r.apart u v e _ _ g

/-- All slots, including empty ones, taken together give exactly the order
on the whole cell. Only slots satisfying the incidence predicate are used. -/
def decomposition : Bundle K b₀ S ≃o Events K a :=
  OrderIso.ofBijective (total r) (total_bijective r) (total_order r)

theorem decomposition_mk (i : I) (u : S i) (x : Events K (b₀ i)) :
    decomposition r ⟨⟨i,u⟩,x⟩ = enter r i u x := rfl
end Regions

end
end WeakUnits.Geometry.Occurrence
