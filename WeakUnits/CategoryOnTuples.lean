module
public import WeakUnits.TupleSpineDetection
public import WeakUnits.InnerStringModels

@[expose] public section

/-! # Category objects defined by globularity, Segal maps and enriched hom objects -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

structure CategoryObject (P : Inner C) (X : Pre (delta C)) : Prop extends Reduced X where
  segal : Segal (rows X)
  homs : ∀ z : Tuple.Points X 1, P.holds (Tuple.fibre X z)

variable {P : Inner C}

theorem CategoryObject.regular (d : CategoryObject P X) :
    Prolong.Full.Regular X := ⟨d.fibrant,d.zero,d.segal⟩

theorem Split.hom_iff (P : Inner C) (h : InjectiveFibrant X) (z : Tuple.Points X n) :
    P.holds (Bundle.fibre (family h) z) ↔ P.holds (Tuple.fibre X z) :=
  P.respect ((Bundle.rows (family h)).kan z) (Site.object_kan (Tuple.injective h z))
    (out h z) (fun x => HEquiv.of_iso (identify h z x))

theorem category_iff (P : Inner C) (h : Reduced X) :
    IsBundle P (Split.family h.fibrant) ↔ CategoryObject P X := by
  refine (Rows.algebra_iff _ _).trans ?_
  constructor
  · rintro ⟨s,e⟩
    exact ⟨h,(Split.segal_iff h).mp s,fun z => (Split.hom_iff P h.fibrant z).mp (e _)⟩
  · intro r
    exact ⟨(Split.segal_iff h).mpr r.segal,fun z =>
      (Split.hom_iff P h.fibrant z).mpr (r.homs z)⟩

theorem presented_iff {R : Pre C → Prop} (Q : Theory R) :
    CategoryObject (Inner.presented Q) X ↔
      Prolong.Full.Regular X ∧ ∀ z : Tuple.Points X 1, R (Tuple.fibre X z) :=
  ⟨fun h => ⟨h.regular,fun z => (Inner.agrees Q (Tuple.injective h.fibrant z)).mp (h.homs z)⟩,
    fun h => ⟨⟨h.1.injective,h.1.zero⟩,h.1.spines,fun z =>
      (Inner.agrees Q (Tuple.injective h.1.injective z)).mpr (h.2 z)⟩⟩

theorem CategoryObject.tuple {R : Pre C → Prop} {Q : Theory R}
    (h : CategoryObject (Inner.presented Q) X) (z : Tuple.Points X n) : R (Tuple.fibre X z) :=
  (Inner.agrees Q (Tuple.injective h.fibrant z)).mp
    ((Split.hom_iff _ h.fibrant z).mp (Inner.all_strings Q
      ((category_iff _ h.toReduced).mpr h) z))

end
end WeakUnits.Theta.Positive.Rect.Algebra
