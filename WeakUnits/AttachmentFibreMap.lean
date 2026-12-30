module
public import WeakUnits.PrincipalHomotopyFibre
public import WeakUnits.HomotopyFibreOfConstants

@[expose] public section

/-! # The fibre comparison at the named obstruction, after any two changes of model -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
variable {S : Stage B} {d : Problem B T U}
variable (S : Stage B) (d : Problem B T U)
open Pasting.Fillers (obstruction finish)
open Diagram.Base (constants fibreOfConstants named)
variable {R : Support C} (s : (S.family d).limit.obj 0)

theorem named_fibre (a : S.Proper R) (h : SegalFibrant R T) :
    ∃ e : Map d.solutions (fibreOfConstants (S.obstruction d s)), HEquiv e ∧
      e.thenMap (Pasting.Fork.last _ _) = d.localize S.globe.label := by
  unfold fibreOfConstants Stage.obstruction
  rw [Diagram.Base.named_readCone]
  exact S.homotopy_fibre d s a h

theorem change_fibre (a : S.Proper R) (h : SegalFibrant R T)
    {I : Category.{0,0}} (u : Map (nerve I) (nerve S.punctured)) (v : Map (S.target d) L)
    (k : KanObject L) (b : HEquiv u) (c : HEquiv v) :
    ∃ e : Map d.solutions (fibreOfConstants ((u.thenMap (S.obstruction d s)).thenMap v)),
      HEquiv e ∧ e.thenMap (Pasting.Fork.last _ _) = (d.localize S.globe.label).thenMap v := by
  obtain ⟨f,m,w⟩ := S.named_fibre d s a h
  refine ⟨f.thenMap (Diagram.Base.compareConstants u v _),
    m.comp (Diagram.Base.compareConstants_equiv _ _ _ (S.target_kan d h.injective) k b c),?_⟩
  exact congrArg (fun z => Map.thenMap z v) w

end Stage
end WeakUnits.Theta.Attachment
