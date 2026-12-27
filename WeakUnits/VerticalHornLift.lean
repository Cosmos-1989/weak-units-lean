module
public import WeakUnits.LiftAlongPair

@[expose] public section

/-! # All positive-dimensional horn lifts from the relative cylinder tests -/

namespace WeakUnits.Rezk.Kan.Horns
open Tamsamani Transfer
noncomputable section
universe u v w
variable {n m k l : Nat}

def simplex (n : Nat) : Space.{0} 0 where
  pt _ k := Delta k n
  res _ a x := a.comp x
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def horn (i : Fin (n+1)) : Part (simplex n) where
  has x := ∃ j, j ≠ i ∧ ∀ b, x.app b ≠ j
  stable _ s _ e := by
    obtain ⟨j,a,h⟩ := e
    exact ⟨j,a,fun b => h (s.app b)⟩

/-- Move first from the lower envelope to the apex, then from that
same envelope to the original simplex. No new vertex except the apex
can be introduced in either motion. -/
def position (outward : Bool) (i : Fin (n+1)) (t : Fin 2) (x : Fin (n+1)) :=
  if t = 0 then (if x ≤ i then x else i) else (if outward then x else i)

theorem increasing (outward : Bool) {i x y : Fin (n+1)} {s t : Fin 2}
    (ds : s ≤ t) (dx : x ≤ y) : position outward i s x ≤ position outward i t y := by
  cases outward <;> simp only [position,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    repeat' split
    all_goals omega

def move (outward : Bool) (i : Fin (n+1)) (t : Delta k 1) (x : Delta k n) : Delta k n :=
  ⟨fun j => position outward i (t.app j) (x.app j),
    fun a b h => increasing _ (t.mono a b h) (x.mono a b h)⟩

theorem stays (outward : Bool) (i : Fin (n+1)) (t : Delta k 1) (x : Delta k n)
    (h : (horn i).has (p := ()) x) : (horn i).has (p := ()) (move outward i t x) := by
  obtain ⟨j,ne,u⟩ := h
  refine ⟨j,ne,?_⟩
  intro b
  change position outward i (t.app b) (x.app b) ≠ j
  unfold position
  repeat' split
  all_goals first | exact u b | exact Ne.symm ne

def motion (outward : Bool) (i : Fin (n+1)) : Motion (horn i) where
  big := ⟨fun x => move outward i x.1 x.2,fun _ _ _ => rfl⟩
  small := ⟨fun x => ⟨_,stays outward i x.1 x.2.val x.2.property⟩,fun _ _ _ => rfl⟩
  square := rfl

def apex (i : Fin (n+2)) : Hom (simplex (n+1)) (horn i).obj where
  app {_ k} _ := ⟨(Delta.drop k).comp (Delta.point i),by
    let j : Fin (n+2) := if i = 0 then ⟨1,by omega⟩ else 0
    have ne : j ≠ i := by
      unfold j
      split
      · rename_i h
        rw [h]
        intro e
        exact Nat.noConfusion (show 1 = 0 from congrArg Fin.val e)
      · exact Ne.symm (by assumption)
    exact ⟨j,ne,fun _ => Ne.symm ne⟩⟩
  nat _ _ _ := rfl

theorem lifting {X : Space.{u} 0} {Y : Space.{v} 0} {f : Hom X Y} (d : FibreMap f)
    (i : Fin (n+2)) : Lift (horn i) f :=
  contract d (motion false i) (motion true i) (apex i) rfl rfl rfl rfl rfl rfl

end
end WeakUnits.Rezk.Kan.Horns
