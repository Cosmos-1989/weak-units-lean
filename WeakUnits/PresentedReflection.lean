module
public import WeakUnits.InjectiveTheory
public import WeakUnits.EquivalenceSpan

@[expose] public section

/-! # A functorial enriched reflection for every family of injective tests -/

namespace WeakUnits.Theta.Positive
open Site SmallObject Entire
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {M N : Pre C → Prop} {X Y Z T : Pre C}

namespace Theory
variable (P : Theory M)

def obj (X : Pre C) := Fill.obj P.test X

def map (a : Transform X Y) : Transform (P.obj X) (P.obj Y) := Fill.map P.test a

def unit (X : Pre C) : Transform X (P.obj X) := Fill.η P.test X

theorem model (X : Pre C) : M (P.obj X) :=
  P.criterion (Fill.fibrant _ _) (Fill.extends_all _ _)

theorem map_id (X : Pre C) : P.map (Transform.id X) = Transform.id (P.obj X) :=
  Fill.map_id _ _

theorem map_seq (a : Transform X Y) (b : Transform Y Z) :
    P.map (a.thenMap b) = (P.map a).thenMap (P.map b) := Fill.map_seq _ _ _

theorem natural (a : Transform X Y) :
    (P.unit X).thenMap (P.map a) = a.thenMap (P.unit Y) := Fill.natural _ _

theorem mono (X : Pre C) : Mono (P.unit X) := Fill.mono _ _

theorem universal (X : Pre C) (k : M T) :
    TrivialFibration ((P.unit X).into T) :=
  Fill.universal _ _ (P.fibrant k) (P.valid k)

def Local (M : Pre C → Prop) (a : Transform X Y) : Prop := ∀ T, M T → HEquiv (a.into T)

def Pointwise (a : Transform X Y) : Prop := ∀ x, HEquiv (a.val x)

theorem unit_local (X : Pre C) : Local M (P.unit X) :=
  fun _ k => HEquiv.of_trivial (P.universal X k)

theorem preserves_iff (a : Transform X Y) : Local M (P.map a) ↔ Local M a := by
  have h (T : Pre C) :
      ((P.map a).into T).thenMap ((P.unit X).into T) =
        ((P.unit Y).into T).thenMap (a.into T) :=
    congrArg (fun j => j.into T) (P.natural a)
  constructor
  · intro k T t
    apply HEquiv.cancel_left (P.unit_local Y _ t)
    rw [← h T]
    exact (k _ t).comp (P.unit_local X _ t)
  intro k T t
  apply HEquiv.cancel_right (P.unit_local X _ t)
  rw [h T]
  exact (P.unit_local Y _ t).comp (k _ t)

variable {a : Transform X Y}

include P in
theorem of_pointwise (h : Pointwise a) : Local M a :=
  fun _ k => Entire.into_equiv h (P.fibrant k)

theorem Local.inverse (h : Local M a) (k : M X) (l : M Y) :
    ∃ b : Transform Y X, (X.maps X).cls (a.thenMap b).plain =
      (X.maps X).cls (Transform.id X).plain ∧ (Y.maps Y).cls (b.thenMap a).plain =
      (Y.maps Y).cls (Transform.id Y).plain := by
  obtain ⟨s,e⟩ := (h X k).onto (Transform.id X).plain
  rw [← Transform.plain_forget s] at e
  exact ⟨Transform.forget s,e,(h _ l).one (congrArg (a.out X).components e)⟩

include P in
theorem local_iff (k : M X) (l : M Y) :
    Local M a ↔ Pointwise a := by
  refine ⟨fun h => ?_,P.of_pointwise⟩
  obtain ⟨b,s,t⟩ := h.inverse k l
  exact fun x => ⟨b.val x,Row.at_entry s x,Row.at_entry t x⟩

theorem detects (a : Transform X Y) : Local M a ↔ Pointwise (P.map a) :=
  (P.preserves_iff _).symm.trans (P.local_iff (P.model _) (P.model _))

theorem on_model (k : M X) : Pointwise (P.unit X) :=
  (P.local_iff k (P.model X)).mp (P.unit_local X)

theorem idempotent (X : Pre C) : Pointwise (P.unit (P.obj X)) := P.on_model (P.model X)

theorem coherent (X : Pre C) :
    ((P.obj X).maps (P.obj (P.obj X))).cls (P.map (P.unit X)).plain =
      ((P.obj X).maps (P.obj (P.obj X))).cls (P.unit (P.obj X)).plain :=
  (P.unit_local X _ (P.model (P.obj X))).one
    (congrArg (fun a => (X.maps _).cls (Transform.plain a)) (P.natural (P.unit X)))

end Theory
end
end WeakUnits.Theta.Positive
