module
public import WeakUnits.UnionComponents

@[expose] public section

/-! # Homotopies and equivalences restrict to selected components -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

variable {U : Part A} {V : Part B}

theorem Closed.reflect (e : Closed V) {a b : Hom A V.obj}
    (h : Homotopic (a.comp (incl V)) (b.comp (incl V))) : Homotopic a b := by
  have j {p q : Hom A B} (w : Homotopic p q) :
      ∀ u v : Hom A V.obj, p = u.comp (incl V) → q = v.comp (incl V) → Homotopic u v := by
    induction w with
    | refl =>
      intro s t l r
      have eq : s = t := Hom.ext fun x => Subtype.ext (app_eq (l.symm.trans r) x)
      rw [eq]; exact .refl _
    | edge w =>
      intro s t l r
      have k : Lands V (evaluate w 0) :=
        fun x => (congrArg (fun y => V.has y) (app_eq l x)).mpr (s.app x).property
      exact .of_edge (land w (e.on_cylinder 0 k))
        (Hom.ext fun x => Subtype.ext (app_eq l x)) (Hom.ext fun x => Subtype.ext (app_eq r x))
    | symm _ j => exact fun _ _ l r => (j _ _ r l).symm
    | @trans s u t w _ j k =>
      intro a b l r
      have d : Lands V u := (e.iff w).mp
        (fun x => (congrArg (fun y => V.has y) (app_eq l x)).mpr (a.app x).property)
      exact (j a (land u d) l rfl).trans (k _ _ rfl r)
  exact j h _ _ rfl rfl

theorem Closed.fibrant (d : Closed V) (h : Fibrant B) : Fibrant V.obj :=
  d.fibre.domain h

def Preserves (f : Hom A B) (U : Part A) (V : Part B) :=
  ∀ {p k} (x : A.pt p k), U.has x → V.has (f.app x)

def cut (f : Hom A B) (h : Preserves f U V) : Hom U.obj V.obj :=
  land ((incl U).comp f) (fun x => h _ x.property)

theorem Invertible.restrict (d : Invertible f) (a : Closed U) (b : Closed V)
    (e : ∀ {p k} (x : A.pt p k), U.has x ↔ V.has (f.app x)) :
    Invertible (cut f (U := U) (V := V) (fun x => (e x).mp)) := by
  obtain ⟨s,l,r⟩ := d
  have k : Lands V ((incl V).comp (s.comp f)) :=
    (b.iff (r.pre (incl V))).mp (fun x => x.property)
  let t := cut s (U := V) (V := U) (fun x h => (e _).mpr (k ⟨x,h⟩))
  exact ⟨t,a.reflect (l.pre (incl U)),b.reflect (r.pre (incl V))⟩

end
end WeakUnits.Rezk.Kan
