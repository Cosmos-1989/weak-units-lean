module
public import Geometry.CliqueSubstitution

@[expose] public section

/-! # The disjoint union of the supports of a clique embeds into the event poset -/
namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
open Rewriting.NamedRegions
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}
    {A : Signature P.Edge} (p : C.Two x y)
    (F : Fill A P.sig) (S : A.Box → (drawing p.val).Event → Prop)
abbrev Boxes (a : A.Box) := {e : Events (planeBook P) p.val // S a e.name}

abbrev Occupied (I : Set A.Box) := Σ a : I, Boxes p S a.val

def occupy {I : Set A.Box} (u : Occupied p S I) : Events (planeBook P) p.val :=
  u.2.val

theorem nonempty_box {a : A.Box} (w : valid p F S a) :
    Nonempty (Boxes p S a) := by
  obtain ⟨e,h⟩ := (Classical.choice w).nonempty
  exact ⟨⟨⟨e⟩,h⟩⟩

variable {I : Set A.Box}

theorem disjoint (v : interprets p F S I) :
    NamedRegions.Disjoint (supports S (fun a : I => a.val)) := by
  obtain ⟨s,⟨_,_,h⟩,_⟩ := v
  exact h.disjoint

theorem occupy_injective (v : interprets p F S I) :
    Function.Injective (occupy p S (I := I)) := by
  rintro ⟨a,e,h⟩ ⟨b,f,k⟩ q
  obtain rfl : e = f := q
  obtain rfl : a = b := disjoint p F S v h k
  rfl

theorem fits (h : F.Complete) (v : interprets p F S I) :
    ∃ f : I → Events (planeBook P) p.val, Function.Injective f ∧ ∀ a, S a.val (f a).name := by
  have o := ((flag_criterion p F S h I).mp v).1
  let w (a : I) := Classical.choice (nonempty_box p F S (o a a.property))
  refine ⟨fun a => (w a).val,?_,fun a => (w a).property⟩
  intro a b t
  change (w a).val = (w b).val at t
  have q := (w b).property
  rw [← t] at q
  exact disjoint p F S v (w a).property q

end
end WeakUnits.Geometry.Occurrence.Plane
