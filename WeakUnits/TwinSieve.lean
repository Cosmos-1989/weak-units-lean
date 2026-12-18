module
public import WeakUnits.TwinColumns

@[expose] public section

/-! # Filling two moving columns relative to the two simultaneous faces -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Twin
noncomputable section
open Pasting.Arc (atEnd Still)
open Boundary (under)
variable {S : Support C} {Z : Simp} {X : Pre (wreath C)}
  {A : Boundary (restrict W.step X) Z} {R : Shape C}

variable {s : Bool → C.hom x y} {r : C.hom y x}
    {p : Label (spine y) (X.level 1)} {e : Fin 2 → (X.obj (panel y)).obj 0}
    (ends : ∀ (j : Fin 2) i, atEnd (p.val _ (column_in j)) i =
      (X.act (column (panel y) j)).app (e i))
    (stat : ∀ (j : Fin 2) i, (X.act (up (s i))).app (p.val _ (column_in j)) =
      (X.obj (susp x)).constant ((X.act (up (s i))).app
        ((X.act (column (panel y) j)).app (e 0))) 1)
    (ends_fix : ∀ j i, (X.act (bothCols (s j))).app (e i) = (X.act (bothCols (s j))).app (e 0))

include ends in
theorem on_spine (f : Hom R (panel y)) (u : (spine y).has f) (i) :
    atEnd (p.val f u) i = (X.act f).app (e i) := by
  obtain ⟨j,a,rfl⟩ := through f u
  erw [post (p := p) a j u,← Pasting.Arc.natural,ends]
  exact X.comp _ _ _

include stat in
theorem common (r : C.hom y x) (h : ∀ i, C.mul (s i) r = C.unit x)
    (f : Hom R (panel y)) (u : (spine y).has f) (k : (fixed s).has f) :
    p.val _ u = (X.obj R).constant ((X.act f).app (e 0)) 1 := by
  obtain ⟨j,a,rfl⟩ := through f u
  obtain ⟨i,z⟩ := retract r h a j k
  let b := mul a (up r)
  have l := (spine y).stable (mul b (up (s i))) (column_in (y := y) j)
  refine (p.congr u l z.symm).trans ?_
  refine (post (p := p) _ j l).trans ?_
  refine (X.comp b (up (s i)) _).symm.trans ?_
  rw [stat]
  refine ((X.act b).natural _ _).trans ?_
  apply congrArg (fun t => (X.obj R).constant t 1)
  exact (X.comp b _ _).trans ((X.comp _ _ _).trans (congrArg (fun f => (X.act f).app _) z))

include ends_fix in
theorem frozen (f : Hom R (panel y)) (h : (fixed s).has f) (i) :
    (X.act f).app (e i) = (X.act f).app (e 0) := by
  obtain ⟨j,a,rfl⟩ := h
  exact (X.comp _ _ _).symm.trans ((congrArg (X.act a).app (ends_fix j i)).trans (X.comp _ _ _))

include ends stat ends_fix in
theorem fill (g : A.Good S.wreathSystem) (b : ∀ i, S.inert (s i))
    (h : ∀ i, C.mul (s i) r = C.unit x) :
    ∃ u : (X.obj (panel y)).obj 1, (∀ i, atEnd u i = e i) ∧
      ∀ i, (X.act (bothCols (s i))).app u =
        (X.obj (panel x)).constant ((X.act (bothCols (s i))).app (e 0)) 1 := by
  obtain ⟨u,v,_,z⟩ := g.fixed_edge (cover_supported S (panel y)) (core_sub _ _)
    (supported b) e p (on_spine ends) (common stat r h) (frozen ends_fix)
    (fun Y => ⟨vertex Y 0 (Nat.zero_le _)⟩) (every_vertex s)
  exact ⟨u,v,fun i => z _ ⟨i,unit _,Theta.left _⟩⟩
end
end Twin
end Positive
end WeakUnits.Theta
