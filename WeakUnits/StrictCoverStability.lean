module
public import WeakUnits.StrictCellCone
public import WeakUnits.CoverIdentityActions

@[expose] public section

/-! # Cellular covers are stable under strict fibre products -/
namespace WeakUnits.Cells.BaseChange
open Step (nextMap)
variable {A B C D : Four.{0}} {p : StrictMap A C} {q : StrictMap B C}

open Theta.Indexed (CoversAll)
namespace Product
variable (P : Product p q)

theorem covers (e : CoversAll q) : CoversAll P.fst where
  obj a := by
    obtain ⟨b,h⟩ := e.obj (p.obj a)
    obtain ⟨x,k,_⟩ := P.full _ _ h.symm
    exact ⟨x,k⟩
  one := P.one.onto e.one
  two := P.two.onto e.two
  three := P.three.onto e.three
  four a := ⟨P.four.injective (fun b => (e.four b).1) a,
    P.four.onto (fun b => (e.four b).2) a⟩

theorem covers_right (e : CoversAll p) : CoversAll P.snd where
  obj b := by
    obtain ⟨a,h⟩ := e.obj (q.obj b)
    obtain ⟨x,_,k⟩ := P.full _ _ h
    exact ⟨x,k⟩
  one := P.one.flip.onto e.one
  two := P.two.flip.onto e.two
  three := P.three.flip.onto e.three
  four a := ⟨P.four.flip.injective (fun b => (e.four b).1) a,
    P.four.flip.onto (fun b => (e.four b).2) a⟩

theorem unital (h : StrictMap.Unital p) (e : CoversAll q) : StrictMap.Unital P.snd := by
  apply e.reflects
  rw [← P.comm]
  exact StrictMap.unital_seq (P.covers e).unital h

theorem lift_unital (e : CoversAll q) {u : StrictMap D P.src}
    (h : StrictMap.Unital (u.seq P.fst)) : StrictMap.Unital u :=
  (P.covers e).reflects h

end Product
end WeakUnits.Cells.BaseChange
