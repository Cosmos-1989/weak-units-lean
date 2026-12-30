module
public import WeakUnits.SquareOrbitModel

@[expose] public section

/-! # The event order on the square orbit of any replacement word -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders
variable {P : Rules} {Z : Three P}

open Marked

def orbitEvents (l : Steps3 Z) : Events (orbitModel Z) (orbit l) (Fin l.length) where
  base := List.finRange _
  nodup := List.nodup_finRange _
  all := List.mem_finRange
  rel := precedes l
  irr := (strict_order l).1
  trans := (strict_order l).2
  start := by
    have h := (system (nd_number l)).extends_order (Marked.start (number l))
    rw [show order (start (number l)) = List.finRange _ from labels_number _] at h
    exact h
  run w k := Graph l k w
  schedule perm ext := by
    obtain ⟨_,h,_⟩ := (linearization l _).mp ⟨perm,ext⟩
    exact ⟨_,h⟩
  valid := by
    intro k
    change orbit l = orbit k ↔ _
    rw [orbit_eq,intrinsic]
    exact ⟨fun ⟨w,h,_⟩ => ⟨w,h⟩,fun ⟨w,h⟩ =>
      ⟨w,h,by
        rintro _ ⟨_,r,e,rfl⟩
        obtain ⟨_,t,u,rfl⟩ := h
        exact congrArg labels (forget_unique (nd_number _) r t (e.trans u.symm))⟩⟩
  orders := by
    rintro _ _ ⟨s,r,rfl,rfl⟩
    have t := (system (nd_number l)).extends_order ⟨s,r⟩
    exact ⟨by simpa using r.perm,t⟩
  size := by rintro _ _ ⟨s,_,rfl,rfl⟩; simp [labels,plain]
  named := by
    rintro _ _ _ ⟨s,r,rfl,rfl⟩ ⟨t,g,e,rfl⟩
    exact congrArg labels (forget_unique (nd_number _) r g e.symm)
  actual := by
    rintro _ _ _ ⟨s,r,rfl,rfl⟩ ⟨t,g,rfl,e⟩
    obtain ⟨_,u⟩ := r.symm.trans g
    exact congrArg plain (rigidity u (r.perm.nodup (nd_number _)) e.symm)
  lift := by
    rintro _ _ _ _ ⟨s,r,rfl,rfl⟩ h
    obtain ⟨_,_,_,_,_,a,b,m,u,v⟩ := lift_at h
    exact ⟨_,_,_,_,a,b,_,r.trans (.step m),u,v⟩
  exchange := by
    rintro p' q a b _ ⟨s,r,rfl,e⟩ h k
    have f : Flip a b (labels s) (p' ++ b::a::q) := e.symm ▸ Flip.after _ _ _ _
    obtain ⟨u,m,t⟩ := (execute r f).mpr ⟨h,k⟩
    exact ⟨_,⟨_,r.trans (.step m),rfl,t⟩,swap_at (r.perm.nodup (nd_number _)) m e t⟩

end WeakUnits.Rewriting.Syntax
