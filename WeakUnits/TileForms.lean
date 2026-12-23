module
public import WeakUnits.TileProducts

@[expose] public section

/-! # Endomorphism actions and comparisons on composable pairs -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

/-- The admitted local units are closed under the outer product.
Each is cancellable on both sides in the groupoid of top cells. -/
structure Domain (G : Grid) where
  marked : G.Cell → Prop
  regular : ∀ {p}, marked p → Regular p
  tensor : ∀ {p q}, marked p → marked q → marked (p ⊠ q)
  existsAt : ∀ x, ∃ p m, G.src p = x ∧ marked p ∧ (m ∶ p ◇ p ⟹ p)

structure Pair (e : G.Obj) (s t : G.Cell) : Prop where
  fst : Face s
  snd : Face t
  mid : G.tgt s = G.src t
  endAt : G.tgt t = e

variable {e : G.Obj} {s t : G.Cell}

theorem Pair.byIso (i : Pair e a b) (p : f ∶ a ⟹ s) (q : g ∶ b ⟹ t) : Pair e s t :=
  ⟨p.cod,q.cod,p.tgt.trans (i.mid.trans q.src.symm),q.tgt.trans i.endAt⟩

theorem Pair.first (i : Pair e a b) (z : Face s) : Pair e (s ◇ a) b :=
  ⟨z.v i.fst,i.snd,(tv _ _).trans i.mid,i.endAt⟩

theorem Pair.last (i : Pair e a b) (z : Face s) (h : G.tgt s = G.src a) : Pair e s (a ◇ b) :=
  ⟨z,i.fst.v i.snd,h.trans (sv _ _).symm,(tv _ _).trans i.endAt⟩

/-- Values off the domain are fixed so that pointwise equality on valid
inputs implies ordinary equality of forms. -/
structure Form (e : G.Obj) where
  val : G.Cell → G.Cell → G.Cell
  away : ∀ a b, ¬Pair e a b → val a b = a

namespace Form
def make (e : G.Obj) (w : G.Cell → G.Cell → G.Cell) : Form e := by
  classical
  exact ⟨fun a b => if Pair e a b then w a b else a,fun _ _ h => ite_eq_right h⟩

theorem at_pair (w : G.Cell → G.Cell → G.Cell) (h : Pair e a b) :
    (make e w).val a b = w a b := ite_eq_left h

theorem ext {p q : Form e} (h : ∀ s t, Pair e s t → p.val s t = q.val s t) : p = q := by
  have k : p.val = q.val := by
    funext s t
    by_cases d : Pair e s t
    · exact h s t d
    rw [p.away _ _ d,q.away _ _ d]
  cases p
  cases q
  cases k
  rfl
end Form

structure IsAction (e : G.Obj) (p : G.Cell) (F : G.Cell → G.Cell) : Prop where
  start : ∀ a, G.src (F a) = G.src p ⊛ G.src a
  finish : ∀ a, G.tgt (F a) = e
  map : ∀ {f a b}, f ∶ a ⟹ b → F f ∶ F a ⟹ F b
  seq : ∀ {f g a b c}, f ∶ a ⟹ b → g ∶ b ⟹ c → F (f ≫ g) = F f ≫ F g

namespace IsAction
variable {p q : G.Cell} {F H : G.Cell → G.Cell}
  (u₀ : IsAction e p F)
include u₀

theorem face (a : G.Cell) (r : Face a) : Face (F a) := (u₀.map r.link).dom

theorem mul (v₀ : IsAction e q H) : IsAction e (p ⊠ q) (F ∘ H) where
  start a := by simp only [Function.comp_apply,u₀.start,v₀.start,sh]; exact (G.assoc _ _ _).symm
  finish _ := u₀.finish _
  map f := u₀.map (v₀.map f)
  seq f g := (congrArg F (v₀.seq f g)).trans (u₀.seq (v₀.map f) (v₀.map g))

end IsAction

end
end WeakUnits.Tiles
