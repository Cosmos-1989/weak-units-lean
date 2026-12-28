module
public import WeakUnits.FullTupleRange
public import WeakUnits.MappingDetection

@[expose] public section

/-! # Choosing an equivalence strictly under a prescribed subspace -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {D : Space.{w} n} {f : Hom A B}

/-- Extend a deformation along a monomorphism and take its new endpoint. -/
theorem Mono.adjust (m : Mono f) {g : Hom B D} {s : Hom A D} (k : Fibrant D)
    (h : Homotopic (f.comp g) s) : ∃ r : Hom B D, f.comp r = s ∧ Homotopic g r := by
  have t : Homotopic ((incl (range f)).comp g) (m.decode.comp s) := by
    have e : m.decode.comp (f.comp g) = (incl (range f)).comp g :=
      congrArg (fun a => Hom.comp a g) m.onto
    exact e ▸ h.pre m.decode
  obtain ⟨r,e,v⟩ := (k.restriction (range f)).moves t.names (name g) rfl
  have a : (incl (range f)).comp (value r) = m.decode.comp s := congrArg value e
  refine ⟨value r,Hom.ext fun x => ?_,v.values⟩
  exact (app_eq a ⟨f.app x,x,rfl⟩).trans (congrArg s.app (m.origin x))

theorem lift_under_mono {T : Space.{z} n} (d : Mono f) (a : Hom B T) (b : Hom D T)
    (s : Hom A D) (k : Fibrant D) (v : Invertible b) (e : f.comp a = s.comp b) :
    ∃ r : Hom B D, f.comp r = s ∧ Homotopic (r.comp b) a := by
  obtain ⟨i,l,w⟩ := v
  have q : Homotopic (f.comp (a.comp i)) s := by
    change Homotopic ((f.comp a).comp i) _
    rw [e]
    exact l.symm.pre s
  obtain ⟨r,t,p⟩ := d.adjust k q
  exact ⟨r,t,(p.symm.post b).trans (w.symm.pre a)⟩

end
end WeakUnits.Rezk.Kan
