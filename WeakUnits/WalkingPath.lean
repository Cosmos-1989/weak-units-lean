module
public import WeakUnits.FixedSegalMap

@[expose] public section

/-! # Converting a vertical homotopy into a horizontal family of isomorphisms -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace WalkingPath
open CSS (walking)
open Rows (act)
variable {X Y : Space.{1} 1} {T : Space.{1} 0} {a : Tuple X m} {d : Delta n m}

def constant (X : Space.{1} 1) : Part (prod walking X) where
  has t := ∀ i, t.1 i = t.1 0
  stable b _ _ e := fun i => (e (b.1.app i)).trans (e (b.1.app 0)).symm

def atBit (X : Space.{1} 1) (i : Fin 2) : Hom X (prod walking X) :=
  ⟨fun x => (fun _ => i,x),fun _ _ _ => rfl⟩

def clock (i : Fin 2) (s : Delta k 1) := if i = 0 then atTime 0 k else s

theorem clock_start (i : Fin 2) : clock i (atTime 0 k) = atTime 0 k := by
  unfold clock
  split <;> rfl

theorem clock_natural (t : (tube (constant X) 0).obj.pt (key m) l)
    (b : Delta n m) (s : Delta k l) :
    clock (t.val.2.1 (b.app 0)) (s.comp t.val.1) =
      s.comp (clock (t.val.2.1 0) t.val.1) := by
  rcases t.property with e|e
  · rw [e (b.app 0)]
    unfold clock
    split <;> rfl
  rw [e,clock_start]
  exact clock_start _

def start (h : Hom (cylinder X) Y) : Hom (tube (constant X) 0).obj Y where
  app t := h.app (clock (t.val.2.1 0) t.val.1,t.val.2.2)
  nat := by
    intro p q k l b s t
    refine Eq.trans ?_ (h.nat b s (clock (t.val.2.1 0) t.val.1,t.val.2.2))
    exact congrArg h.app (Prod.ext (clock_natural t b.1 s) rfl)

theorem extend (d : Fibrant Y) (h : Hom (cylinder X) Y) :
    ∃ w : Hom (prod walking X) Y, ∀ i, (atBit X i).comp w = evaluate h i := by
  obtain ⟨w,e⟩ := d.tube_large (constant X) 0 (start h)
  refine ⟨evaluate w 1,?_⟩
  intro i
  apply Hom.ext
  intro p k t
  have a := app_eq e (p := p) (k := k) ⟨(atTime 1 k,(fun _ => i),t),Or.inl (fun _ => rfl)⟩
  refine a.trans ?_
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl <;> rfl

end WalkingPath
end
end WeakUnits.Rezk.Kan.MG
