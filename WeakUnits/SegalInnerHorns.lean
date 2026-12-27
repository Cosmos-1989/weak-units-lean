module
public import WeakUnits.ThickFaces

@[expose] public section

/-! # Inner horn restriction is a trivial fibration, with arbitrary parameter spaces -/

namespace WeakUnits.Rezk.Kan.MG.Inner
open Tamsamani Transfer
noncomputable section
open Classical
open CSS (row rowMap spine)
open PastingMonos (UnionSquare)
variable {m n k l r : Nat} {p q : Shape 1} {X : Space.{1} 1}
    {A B : Part (row n)} {S : Part (row m)} {c : Delta m n}
open Rows (skip)
open Pin (Miss)
variable {j : Fin (n+2)} {i : Fin (n+1)}

def horn (i : Fin (n+1)) : Part (row n) where
  has t := ∃ j : Fin (n+1), j ≠ i ∧ Miss t j.val
  stable a _ _ h := by
    obtain ⟨j,u,v⟩ := h
    exact ⟨j,u,fun b => v (a.1.app b)⟩

theorem horn_exact (d : CSS.Complete X) (l : 0 < i.val) (r : i.val < n) :
    Exact X (horn i) := by
  have e : horn i = thick i (fun j => j ≠ i) := by
    apply part_ext
    intro p k t
    refine ⟨Or.inr,?_⟩
    rintro ((b|b)|b)
    · exact ⟨Fin.last n,Ne.symm (Fin.ne_of_lt r),fun u => Nat.ne_of_lt (Nat.lt_of_le_of_lt (b u) r)⟩
    · exact ⟨0,Fin.ne_of_lt l,fun u => Nat.ne_of_gt (Nat.lt_of_lt_of_le l (b u))⟩
    exact b
  rw [e]
  exact thick_exact d _ _ (fun h => h rfl)

theorem family {T : Space.{1} 0} (d : Exact X A)
    (f : Hom (prod A.obj (vert 1 T)) X) :
    ∃ w : Hom (prod (row n) (vert 1 T)) X,
      (prodMap (incl A) (Hom.id (vert 1 T))).comp w = f := by
  obtain ⟨s,t⟩ := section_of_lifts (Trivial.lifts d)
  let v := (enclose f).comp s
  refine ⟨Rezk.Kan.unpack v,?_⟩
  exact (congrArg Rezk.Kan.unpack (show v.comp (restrict (incl A) X) = enclose f from
    Hom.ext fun x => t ((enclose f).app x))).trans (unpack_enclose f)

theorem extend (d : Exact X A) : Extends A X := by
  intro g
  let a : Hom (prod A.obj (vert 1 (terminal 0))) X :=
    ⟨fun x => g.app x.1,fun b s x => g.nat b s x.1⟩
  obtain ⟨w,e⟩ := family d a
  exact ⟨⟨fun t => w.app (t,PUnit.unit),fun b s t => w.nat b s (t,PUnit.unit)⟩,
    Hom.ext fun t => app_eq e (t,PUnit.unit)⟩

theorem fill (d : CSS.Complete X) (l : 0 < i.val) (r : i.val < n) :
    Extends (horn i) X := extend (horn_exact d l r)

end
end WeakUnits.Rezk.Kan.MG.Inner
