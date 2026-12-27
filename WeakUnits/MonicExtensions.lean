module
public import WeakUnits.HorizontalCoinduction

@[expose] public section

/-! # Lifting against arbitrary monomorphisms in any of the universes -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

def range (f : Hom A B) : Part B where
  has y := ∃ x, f.app x = y
  stable := by
    rintro _ _ _ _ a s _ ⟨x,rfl⟩
    exact ⟨_,f.nat a s x⟩

def Mono.decode (h : Mono f) : Hom (range f).obj A where
  app y := y.property.choose
  nat b s y := h _ _ (((range f).obj.res b s y).property.choose_spec.trans
    ((congrArg (B.res b s) y.property.choose_spec.symm).trans
      (f.nat b s y.property.choose).symm))

theorem Mono.onto (h : Mono f) : h.decode.comp f = incl (range f) :=
  Hom.ext fun x => x.property.choose_spec

theorem Mono.origin (h : Mono f) (x : A.pt p k) :
    h.decode.app ⟨f.app x,x,rfl⟩ = x :=
  h _ _ (app_eq h.onto _)

theorem Mono.of_range {g : Hom C D} (h : Mono f) (d : Lift (range f) g) :
    Tree.Orthogonal f g := by
  intro a b e
  obtain ⟨v,t,r⟩ := d (h.decode.comp a) b
    ((congrArg (Hom.comp h.decode) e).trans (congrArg (fun l => Hom.comp l b) h.onto))
  exact ⟨v,Hom.ext fun x => (app_eq t ⟨f.app x,x,rfl⟩).trans (congrArg a.app (h.origin x)),r⟩

theorem Trivial.mono {g : Hom C D} (d : Trivial g) (h : Mono f) :
    Tree.Orthogonal f g :=
  h.of_range (all_lifts d _)

theorem Trivial.of_ortho (j : ∀ {A B : Space.{0} n} {i : Hom A B}, Mono i →
    Tree.Orthogonal i f) : Trivial f :=
  fun t _ => j (i := incl t.face) (fun _ _ _ _ h => Subtype.ext h)

theorem Mono.ortho_iff {g : Hom C D} (h : Mono f) :
    Tree.Orthogonal f g ↔ Lift (range f) g := by
  refine ⟨?_,h.of_range⟩
  intro d a b e
  let j : Hom A (range f).obj :=
    ⟨fun x => ⟨f.app x,x,rfl⟩,fun b s x => Subtype.ext (f.nat b s x)⟩
  obtain ⟨w,v,t⟩ := d (j.comp a) b (congrArg (Hom.comp j) e)
  exact ⟨w,Hom.ext fun x => (congrArg w.app (app_eq h.onto x).symm).trans
    ((app_eq v (h.decode.app x)).trans (congrArg a.app (Subtype.ext (app_eq h.onto x)))),t⟩

end
end WeakUnits.Rezk.Kan
