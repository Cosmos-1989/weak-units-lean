module
public import Geometry.OccurrenceFlags
public import WeakUnits.RegisteredFlags

@[expose] public section

/-! # Unique ideal flags and based nonidentity factorizations in a computad -/

namespace WeakUnits.Geometry.Occurrence
open Words Cutting
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a b c : C}
open Orders Factorizations
open Rewriting Computad Occurrences
variable {P : Rules} {Z : Three P} {D : Computad Z} {x y : D.graph.Obj}
  {p : D.Top x y}

structure FactorsOf (p : D.Top x y) where
  terms : List (D.Top x y)
  valid : D.TopString terms p

structure ChainOf (K : Book M) (a : C) where
  flag : Flag K a

instance : PartialOrder (ChainOf K a) where
  le s t := s.flag.val.Sublist t.flag.val
  le_refl _ := List.Sublist.refl _
  le_trans _ _ _ := List.Sublist.trans
  le_antisymm := by
    rintro ⟨u⟩ ⟨v⟩ h k
    exact congrArg ChainOf.mk (Subtype.ext (List.Sublist.antisymm h k))

theorem nonidentity (f : FactorsOf p) : p ≠ D.id₃ (D.src p) :=
  (genuine p).mpr (product_pos (top3 Z) f.valid.product).1

abbrev ChainsAt (p : D.Top x y) := ChainOf (spaceBook Z) p.val

def records (f : FactorsOf p) (u : ChainsAt p) :=
  cuts p f.terms (encode u.flag)

theorem has_record (f : FactorsOf p) : ∃ u, records f u := by
  obtain ⟨v,g,_⟩ := ((flags p (nonidentity f)).strings _).mp f.valid
  obtain ⟨l,r⟩ := decode (K := spaceBook Z) (a := p.val) ((data p).matches_chain g)
  exact ⟨⟨l⟩,show cuts p f.terms (encode l) from r.symm ▸ g⟩

theorem has_terms (h : p ≠ D.id₃ (D.src p)) (u : ChainsAt p) :
    ∃ f, records f u := by
  obtain ⟨l,g,_⟩ := ((flags p h).chains _).mp (encode_chain u.flag)
  exact ⟨⟨l,(string_iff _ _).mpr ((top3 Z).product_iff.mpr
    ((data p).matches_factors g))⟩,g⟩

theorem unique_record {f : FactorsOf p} {u v : ChainsAt p}
    (r : records f u) (s : records f v) : u = v := by
  obtain ⟨_,_,e⟩ := ((flags p (nonidentity f)).strings _).mp f.valid
  cases u
  cases v
  exact congrArg ChainOf.mk (encode_injective ((e _ r).trans (e _ s).symm))

theorem unique_terms {f g : FactorsOf p} {u : ChainsAt p}
    (r : records f u) (s : records g u) : f = g := by
  obtain ⟨_,_,e⟩ := ((flags p (nonidentity f)).chains _).mp (encode_chain u.flag)
  have a := (e f.terms r).trans (e g.terms s).symm
  cases f; cases g; congr

end
end WeakUnits.Geometry.Occurrence
