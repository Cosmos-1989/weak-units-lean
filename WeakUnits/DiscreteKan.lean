module
public import WeakUnits.LabelSpace

@[expose] public section

/-! # Discrete targets and the two endpoint homotopy tests -/
namespace WeakUnits.Pasting
open Relative Relative.Terminal CutMaps.Nerve
variable {X : Simp}

def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl

def traverse : Simplex interval 1 where
  app i := decide ((i : Fin 2).val = 1)
  mono := by
    intro i j h e
    change (i : Fin 2).val ≤ (j : Fin 2).val at h
    change decide ((i : Fin 2).val = 1) = true at e
    change decide ((j : Fin 2).val = 1) = true
    exact decide_eq_true (Nat.le_antisymm (Nat.le_of_lt_succ (Fin.isLt (n := 2) j))
      (Nat.le_trans (Nat.le_of_eq (of_decide_eq_true e).symm) h))

def repeatAt (n : Nat) : Op 1 n :=
  CutMaps.constant _ (Y := ordinal n) (⟨0,Nat.succ_pos _⟩ : Fin (n+1))

theorem discrete_test (D : Type) : Join.Kan (discrete D).asSpace := by
  intro e Y A f h hf hh he
  refine ⟨fun y _ => f y,fun u y _ => hf u y,?_,fun _ => rfl⟩
  intro n y p t
  let j : Op 0 n := vertex ⟨0,Nat.succ_pos _⟩
  have agree {u v : Y.obj 0} (a : A.holds u) (b : A.holds v) (t : Simplex interval 0)
      (w : u = v) : h u a t = h v b t := by cases w; rfl
  have endAt (d : Bool) :
      h (Y.pull (repeatAt n) y) (A.stable _ _ p) traverse =
        h (Y.pull j y) (A.stable _ _ p) (endpoint 0 d) := by
    let i : Op 0 1 := vertex (if d then 1 else 0)
    have r := hh i _ (A.stable (repeatAt n) _ p) traverse
    have w : Y.pull i (Y.pull (repeatAt n) y) = Y.pull j y := Y.comp _ _ _
    have u : CutMaps.thenMap i traverse = endpoint 0 d := by cases d <;> rfl
    exact r.trans (by rw [u]; exact agree _ _ _ w)
  have k := (endAt e).symm.trans (endAt (t.app (⟨0,Nat.succ_pos _⟩ : Fin (n+1))))
  exact (he y p).symm.trans ((hh j y p (endpoint _ e)).trans (k.trans (hh j y p t).symm))

theorem KanObject.of_test (k : Join.Kan X.asSpace) : KanObject X := by
  intro P U V i u a
  obtain ⟨w,m,l⟩ := Vertical.Anodyne.plain u k
    ⟨fun t g => a.val t.val g,fun f t g => (a.natural (Arrow.fromOp f) t.val g).symm⟩
  exact ⟨⟨fun t g => w ⟨t,g⟩,fun f t g => (m (Theta.Descent.ordinalOp f) ⟨t,g⟩).symm⟩,
    PartialMap.ext fun t g => l ⟨t,i t g⟩ g⟩

theorem discrete_kan (D : Type) : KanObject (discrete D) := KanObject.of_test (discrete_test D)

end WeakUnits.Pasting
