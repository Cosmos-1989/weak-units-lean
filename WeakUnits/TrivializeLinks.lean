module
public import WeakUnits.LocalSystems

@[expose] public section

/-! # Parallel transport relative to a common upper vertex -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {B : Thin} {x y z w : B.Obj} {a b c : D}


namespace Family
variable (F : Family B D) (w : B.Obj) (top : ∀ x, B.le x w)

def meet (x y : B.Obj) (a b : D) := ∃ c, F.edge (top x) a c ∧ F.edge (top y) b c

theorem meet_symm (h : F.meet w top x y a b) : F.meet w top y x b a :=
  h.imp fun _ p => p.symm

theorem meet_trans (h : F.meet w top x y a b) (k : F.meet w top y z b c) :
    F.meet w top x z a c := by
  obtain ⟨r,i,j⟩ := h
  obtain ⟨s,p,q⟩ := k
  cases F.right j p
  exact ⟨r,i,q⟩

theorem meet_src (h : F.meet w top x y a b) : F.live x a :=
  h.elim fun _ p => F.start p.1

theorem meet_det (h : F.meet w top x x a b) : a = b :=
  h.elim fun _ p => F.left p.1 p.2

theorem meet_eq (p : B.le x y) : F.meet w top x y a b ↔ F.edge p a b := by
  constructor
  · rintro ⟨c,u,v⟩
    obtain ⟨d,l⟩ := F.move p (F.start u)
    obtain ⟨e,r⟩ := F.move (top y) (F.stop l)
    cases F.right u (F.mul l r)
    cases F.left v r
    exact l
  intro h
  obtain ⟨c,v⟩ := F.move (top y) (F.stop h)
  exact ⟨_,F.mul h v,v⟩

theorem at_map (s : Simplex B n) (i j : Fin (n+1)) (a b : D) :
    F.meet w top (s.app i) (s.app j) a b ↔ (F.val s).atPair i j a b := by
  rcases Fin.le_total i j with p|p
  · exact (F.meet_eq w top _).trans (F.along s p _ _)
  have e := (F.meet_eq w top _).trans (F.along s p b a)
  exact ⟨fun h => (F.val s).rev (e.mp (F.meet_symm w top h)),
    fun h => F.meet_symm w top (e.mpr ((F.val s).rev h))⟩

theorem transport (x y : B.Obj) (h : F.live x a) :
    ∃ b, F.meet w top x y a b := by
  obtain ⟨c,k⟩ := F.move (top x) h
  obtain ⟨b,t⟩ := F.back (top y) (F.stop k)
  exact ⟨_,_,k,t⟩

end Family
end Covering
end WeakUnits.Join
