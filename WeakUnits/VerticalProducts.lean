module
public import WeakUnits.FunctionComplex

@[expose] public section

/-! # Stability of the vertical test under simplicial pushout products -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Boxes

def union (A : Sub X) (B : Sub Y) : Sub (times X Y) where
  has z := A.has z.1 ∨ B.has z.2
  stable u _ h := h.imp (A.stable u) (B.stable u)

theorem left {A : Sub X} (t : Vertical.Anodyne A.asPart) (B : Sub Y) :
    Vertical.Anodyne (union A B).asPart := by
  intro T Z W k p
  let old : Vertical.Partial (Vertical.box A.asPart (Vertical.box B.asPart W)) T :=
    ⟨fun z h => p.val ((z.1,z.2.1),z.2.2) (or_assoc.mpr h),fun u z h =>
      p.nat u ((z.1,z.2.1),z.2.2) (or_assoc.mpr h)⟩
  obtain ⟨q,n,e⟩ := t k old
  exact ⟨fun z => q (z.1.1,z.1.2,z.2),fun u z => n u (z.1.1,z.1.2,z.2),
    fun z h => e (z.1.1,z.1.2,z.2) (or_assoc.mp h)⟩

theorem right {B : Sub Y} (A : Sub X) (t : Vertical.Anodyne B.asPart) :
    Vertical.Anodyne (union A B).asPart := by
  intro T Z W k p
  let old : Vertical.Partial (Vertical.box B.asPart (Vertical.box A.asPart W)) T :=
    ⟨fun z h => p.val ((z.2.1,z.1),z.2.2) ((or_assoc.mpr h).imp_left Or.symm),fun u z h =>
      p.nat u ((z.2.1,z.1),z.2.2) ((or_assoc.mpr h).imp_left Or.symm)⟩
  obtain ⟨q,n,e⟩ := t k old
  exact ⟨fun z => q (z.1.2,z.1.1,z.2),fun u z => n u (z.1.2,z.1.1,z.2),
    fun z h => e (z.1.2,z.1.1,z.2) (or_assoc.mp (h.imp_left Or.symm))⟩

theorem total {A : Sub X} (t : Vertical.Anodyne A.asPart) :
    Vertical.Anodyne (inside A (full X)) := by
  intro T Z W k p
  let old : Vertical.Partial (Vertical.box A.asPart W) T :=
    ⟨fun z h => p.val (⟨z.1,trivial⟩,z.2) h,fun u z h => p.nat u (⟨z.1,trivial⟩,z.2) h⟩
  obtain ⟨q,n,e⟩ := t k old
  exact ⟨fun z => q (z.1.val,z.2),fun u z => n u (z.1.val,z.2),fun z h => e (z.1.val,z.2) h⟩

def within (U V : Sub K) : Sub V.toSimp := ⟨fun t => U.has t.val,fun u _ => U.stable u⟩

theorem extend {A : Sub X} (t : Vertical.Anodyne A.asPart)
    (k : KanObject Y) (p : PartialMap A Y) :
    ∃ q : Map X Y, ∀ {n} (x : X.obj n) h, q.app x = p.val x h := by
  obtain ⟨q,e⟩ := k (show Below A (full X) from fun _ _ => trivial) (total t) p
  exact ⟨q.global,fun x h => val_eq e x h⟩

end Boxes
end WeakUnits.Pasting
