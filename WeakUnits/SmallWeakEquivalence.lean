module
public import WeakUnits.FibreContraction

@[expose] public section

/-! # A local homotopy on the source suffices for a trivial fibration -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {D : Space.{z} n}
    {f : Hom X Y} {i : Fin 2} {S : Part B}

def Trivial (f : Hom X Y) := Right (fun _ => True) f

theorem Trivial.lifts {X Y : Space.{u} n} {f : Hom X Y} (h : Trivial f) : Lifts f := by
  intro B A a b e
  obtain ⟨g,p,q⟩ := all_lifts h A a b (Hom.ext e)
  exact ⟨g,fun x => app_eq p x,fun x => app_eq q x⟩

theorem lift_of_centred (h : FibreMap f) {s : Hom Y X} (e : s.comp f = Hom.id Y)
    (a : Hom S.obj X) (b : Hom B Y) (j : a.comp f = (incl S).comp b) (v : Centred f s a) :
    ∃ g : Hom B X, (incl S).comp g = a ∧ g.comp f = b := by
  obtain ⟨w,l,r,t⟩ := v
  let d : Data B f 1 := ⟨b.comp s,(forget B).comp b,congrArg (Hom.comp b) e⟩
  obtain ⟨y,⟨_,p⟩,q⟩ := d.lift h (S := S) w
    ⟨r.trans (congrArg (fun u => Hom.comp u s) j),t.trans (congrArg (Hom.comp (forget _)) j)⟩
  exact ⟨evaluate y 0,(congrArg (Hom.comp (atEnd 0 S.obj)) q).trans l,
    congrArg (Hom.comp (atEnd 0 B)) p⟩

/-- The paths on different small domains may be chosen independently.
    Fibration lifting and the global section remove the basepoint loop. -/
theorem FibreMap.trivial (h : FibreMap f) (g : Hom Y X)
    (l : ∀ {B : Space.{0} n} (a : Hom B X), Homotopic a ((a.comp f).comp g))
    (r : Homotopic (g.comp f) (Hom.id Y)) : Trivial f := by
  obtain ⟨s,e,j⟩ := h.section_of r
  intro t _ a b k
  exact lift_of_centred h e a b k (centred e h a ((l a).trans (j.pre _)))

end
end WeakUnits.Rezk.Kan
