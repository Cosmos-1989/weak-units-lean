module
public import WeakUnits.Planar
public import WeakUnits.Factorizations
public import WeakUnits.CutMaps

@[expose] public section

/-!
# The proper-ideal flags of §4.1

Given any finite strict order containing a comparable pair, the nerve of
the poset of nonempty flags of nonempty proper ideals is contractible.
We construct the contraction on flags directly. In particular there is
no assumption that subdivision preserves homotopy equivalences.
-/

namespace WeakUnits.Subdivision
open WeakUnits.Orders WeakUnits.CutMaps WeakUnits.CutMaps.Nerve

variable {E : Type} (R : E → E → Prop)

/-- Proper nonempty ideals, ordered by inclusion. -/
def ideals : Thin where
  Obj := {p : E → Bool // ProperIdeal R p}
  le p q := Included p.val q.val
  refl _ _ h := h
  trans h k a e := k a (h a e)

/-- Count the selected events on an exhaustive enumeration. Repetitions
in the enumeration count with multiplicity and do not affect strictness. -/
def bySize (s : List E) (full : ∀ x, x ∈ s) : Rank (ideals R) where
  atCut p := (s.filter p.val).length
  bound := s.length
  pos p := by
    obtain ⟨x,hx⟩ := p.property.2.1
    exact List.length_pos_iff_exists_mem.mpr ⟨x, List.mem_filter.mpr ⟨full x,hx⟩⟩
  le p := List.length_filter_le _ _
  strict h ne := Factorizations.strict_index s ⟨h,fun e => ne (Subtype.ext e)⟩ full

/-- A finite order admits an exhaustive extension. -/
theorem extension (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (s : List E) (full : ∀ x, x ∈ s) : ∃ t, (∀ x, x ∈ t) ∧ Extends R t := by
  have collapse {a b} (p : Relation.TransGen R a b) : R a b := by
    induction p with
    | single h => exact h
    | tail _ h ih => exact tr _ _ _ ih h
  obtain ⟨r,hr⟩ := Planar.topological (R := R) (fun x p => irr x (collapse p)) s
  let le (x y : E) := decide (r x ≤ r y)
  have sort : (s.mergeSort le).Pairwise (fun x y => le x y = true) := by
    apply List.pairwise_mergeSort
    · intro x y z a b
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b))
    · intro x y
      simpa [le] using Nat.le_total (r x) (r y)
  exact ⟨_, fun x => List.mem_mergeSort.mpr (full x),
    sort.imp (fun {x y} e h => Nat.not_lt_of_ge (of_decide_eq_true e)
      (hr y (full y) x (full x) h))⟩

def identity (X : Thin) : Map X X := ⟨id,fun e => e⟩

theorem flags_identity (X : Thin) : onFlags (identity X) = identity (flags X) := by
  apply map_eq
  intro a
  apply face_eq
  intro x
  exact ⟨fun ⟨y,h,e⟩ => (show y = x from e) ▸ h, fun h => ⟨x,h,rfl⟩⟩

/-- The identity on the nerve of F*(E) is homotopic to a constant
through a finite zigzag of simplicial homotopies. -/
theorem contractible (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (finite : ∃ s : List E, ∀ x, x ∈ s) (pair : ∃ x y, R x y) :
    ∃ v : (flags (ideals R)).Obj, Homotopic (nerve (identity (flags (ideals R))))
      (nerve (constant (flags (ideals R)) (Y := flags (ideals R)) v)) := by
  classical
  obtain ⟨s,full⟩ := finite
  obtain ⟨t,all,ext⟩ := extension R irr tr s full
  obtain ⟨p,f,hp,bounds,mono⟩ := ideal_contraction R irr tr t all ext pair
  let v : (ideals R).Obj := ⟨p,hp⟩
  let m : Map (ideals R) (ideals R) :=
    ⟨fun a => ⟨f a.val,(bounds _ a.property).1⟩,fun h => mono _ _ h⟩
  have l : Below (identity (ideals R)) m := fun a => (bounds _ a.property).2.1
  have r : Below (constant (ideals R) v) m := fun a => (bounds _ a.property).2.2
  have z := (subdivide (bySize R s full) l).join (subdivide (bySize R s full) r).reverse
  rw [flags_identity, flags_constant] at z
  exact ⟨vertex v,homotopic z⟩

end WeakUnits.Subdivision
