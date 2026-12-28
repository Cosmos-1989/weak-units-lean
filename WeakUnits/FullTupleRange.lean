module
public import WeakUnits.SupportedCompletion

@[expose] public section

/-! # Lifting fixed tuples and parametrized cells along monomorphisms -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {D : Space.{w} n} {f : Hom A B}

theorem Mono.factor_through (d : Mono f) (g : Hom D B)
    (h : ∀ {p k} (t : D.pt p k), (range f).has (g.app t)) :
    ∃ b : Hom D A, b.comp f = g := by
  let a : Hom D (range f).obj := ⟨fun t => ⟨_,h t⟩,fun i s t => Subtype.ext (g.nat i s t)⟩
  exact ⟨a.comp d.decode,Hom.ext fun t => app_eq d.onto (a.app t)⟩

theorem Mono.inverse_maps (d : Mono f)
    (h : ∀ {p k} (t : B.pt p k), (range f).has t) :
    ∃ g : Hom B A, f.comp g = Hom.id _ ∧ g.comp f = Hom.id _ := by
  obtain ⟨g,r⟩ := d.factor_through (Hom.id B) h
  exact ⟨g,Hom.ext fun x => d _ _ (app_eq r (f.app x)),r⟩

theorem Mono.equivalence (d : Mono f)
    (h : ∀ {p k} (t : B.pt p k), (range f).has t) : Invertible f := by
  obtain ⟨g,r,s⟩ := d.inverse_maps h
  exact ⟨g,by rw [r]; exact .refl _,by rw [s]; exact .refl _⟩

variable {X : Space.{u} (n+1)} {Y : Space.{v} (n+1)} {j : Hom X Y} {a : Tuple X m}

theorem Mono.tuple (d : Mono j) (a : Tuple X m) : Mono (fibreNat j a) :=
  fun _ _ _ _ h => Subtype.ext (d _ _ (congrArg Subtype.val h))

theorem Mono.tuple_range (d : Mono j) (y : (fibre Y (fun i => j.app (a i))).pt p k)
    (h : (range j).has y.val) : (range (fibreNat j a)).has y := by
  obtain ⟨x,e⟩ := h
  refine ⟨⟨x,fun i => d _ _ ?_⟩,Subtype.ext e⟩
  rw [j.nat,j.nat,e]
  exact y.property i

end
end WeakUnits.Rezk.Kan
