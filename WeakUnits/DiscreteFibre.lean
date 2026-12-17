module
public import WeakUnits.DiscreteProjection

@[expose] public section

/-! # Components of a simplicial set over a discrete base

The comparison keeps the actual point of the base. The path induction
also applies to empty fibres without any default choice of a vertex.
-/
namespace WeakUnits.Pasting
open Components
variable {X Y Z : Simp} {D : Type} {m n : Nat}

def Map.fibre (p : Map X (discrete D)) (d : D) : Simp where
  obj n := {t : X.obj n // p.app t = d}
  act u t := ⟨X.act u t.val,(p.natural u t.val).trans t.property⟩
  ident t := Subtype.ext (X.ident t.val)
  comp u v t := Subtype.ext (X.comp u v t.val)

namespace Map
variable (p : Map X (discrete D)) (d : D)

def embed : Map (p.fibre d) X := ⟨fun t => t.val,fun _ _ => rfl⟩

theorem over (c : (p.fibre d).components) : p.descend ((p.embed d).components c) = d :=
  Quotient.inductionOn c fun x => x.property

def toOver (c : (p.fibre d).components) : {t : X.components // p.descend t = d} :=
  ⟨_,p.over d c⟩

theorem lift_path {x y : X.obj 0} (w : Path X.edges x y)
    (a : p.app x = d) (b : p.app y = d) :
    Path (p.fibre d).edges ⟨x,a⟩ ⟨y,b⟩ := by
  induction w with
  | step e =>
    obtain ⟨s,rfl,rfl⟩ := e
    have h : p.app s = d := (p.natural (Cylinder.const 0 0) s).symm.trans a
    exact .step ⟨⟨s,h⟩,Subtype.ext rfl,Subtype.ext rfl⟩
  | rev _ ih => exact .rev (ih b a)
  | concat l _ ih jh =>
    have h := (p.connected l).symm.trans a
    exact .concat (ih a h) (jh h b)

theorem embed_inj : Function.Injective (p.embed d).components := by
  intro c e
  refine Quotient.inductionOn₂ c e ?_
  intro x y h
  exact Quotient.sound (p.lift_path d (Quotient.exact h) x.property y.property)

theorem embed_onto (c : X.components) (h : p.descend c = d) :
    ∃ b, (p.embed d).components b = c := by
  revert h
  refine Quotient.inductionOn c ?_
  intro x h
  exact ⟨(p.fibre d).cls ⟨x,h⟩,rfl⟩

theorem components_fibre : Function.Injective (p.toOver d) ∧ ∀ t, ∃ b, p.toOver d b = t := by
  refine ⟨fun {_ _} e => p.embed_inj d (congrArg Subtype.val e),?_⟩
  intro t
  obtain ⟨b,h⟩ := p.embed_onto d t.val t.property
  exact ⟨b,Subtype.ext h⟩

end Map

namespace PartialMap
variable {U V : Sub Z} (b : PartialMap V (discrete D)) (d : D)

def slice : Sub Z where
  has t := ∃ k : V.has t, b.val t k = d
  stable := by
    rintro m n u t ⟨k,e⟩
    exact ⟨V.stable u k,(b.natural u t k).trans e⟩

theorem inSlice (i : Below U V) :
    Below ((b.restr i).slice d) (b.slice d) :=
  fun _ h => ⟨i _ h.choose,h.choose_spec⟩

end PartialMap

end WeakUnits.Pasting
