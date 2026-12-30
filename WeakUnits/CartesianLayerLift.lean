module
public import WeakUnits.CartesianCellCovers

@[expose] public section

/-! # Lifting a cone of strict steps over a given boundary lift -/
namespace WeakUnits.Cells.BaseChange
open Theta.Indexed.Bundle (Total move packed)
open Step (nextMap)
variable {R S T U : Type} {d : Nat} {F : Signature R d} {G : Signature S d}
    {H : Signature T d} {K : Signature U d}
    {W : Layer F} {X : Layer G} {Y : Layer H} {Z : Layer K}
    {l : FaceMap F G} {r : FaceMap F H} {f : FaceMap G K} {g : FaceMap H K}

namespace Square
variable {p : Step f X Z} {q : Step g Y Z} (k : Square l r p q)
variable {I : Type} {L : Signature I d} {V : Layer L} {m : FaceMap L F}
    {i : FaceMap L G} {j : FaceMap L H}

theorem lift (m : FaceMap L F) (a : Step i V X) (b : Step j V Y)
    (e : m.seq l = i) (h : m.seq r = j) (c : (a.seq p).pack = (b.seq q).pack) :
    ∃ u : Step m V k.src, (u.seq k.fst).pack = a.pack ∧ (u.seq k.snd).pack = b.pack := by
  subst i j
  have t (w : I) (x : V.X w) : ∃ y, k.fst.val (m.map w) y = a.val w x ∧
      k.snd.val (m.map w) y = b.val w x :=
    k.full _ _ _ (congrArg (fun s : Step.Bundle V Z => move s.2 ⟨w,x⟩) c)
  let u := fun w x => Classical.choose (t w x)
  have u₁ (w) (x) : k.fst.val (m.map w) (u w x) = a.val w x := (Classical.choose_spec (t w x)).1
  have u₂ (w) (x) : k.snd.val (m.map w) (u w x) = b.val w x := (Classical.choose_spec (t w x)).2
  have mul : Preserves V (m.pull k.src) u := by
    intro n w d z s x y
    apply k.joint
    · refine (u₁ z _).trans ((a.mult s x y).trans (Eq.trans ?_
        (k.fst.mult (m.joint s) (u w x) (u d y)).symm))
      rw [u₁,u₁]
      rfl
    · refine (u₂ z _).trans ((b.mult s x y).trans (Eq.trans ?_
        (k.snd.mult (m.joint s) (u w x) (u d y)).symm))
      rw [u₂,u₂]
      rfl
  exact ⟨⟨u,mul⟩,congrArg Step.pack (Step.ext u₁),congrArg Step.pack (Step.ext u₂)⟩

theorem unique {a b : Step m V k.src}
    (e : (a.seq k.fst).pack = (b.seq k.fst).pack)
    (h : (a.seq k.snd).pack = (b.seq k.snd).pack) : a = b := by
  apply Step.ext
  intro w x
  exact k.joint _ _ _
    (congrArg (fun v => v.val w x) (Step.unpack e))
    (congrArg (fun v => v.val w x) (Step.unpack h))

end Square
end WeakUnits.Cells.BaseChange
