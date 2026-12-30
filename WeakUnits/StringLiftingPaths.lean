module
public import WeakUnits.NamedStrings

@[expose] public section

/-! # Pulling common refinements back to a word with arbitrary labels -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
variable {L : U.Ends → Type} {w : Tile L}

theorem Steps.pre {u v : StringOf x → StringOf r} (p : Steps x r n u v)
    {j : StringOf w → StringOf x} (hj : Ordered j) :
    Steps w r n (fun d => u (j d)) (fun d => v (j d)) := by
  induction p with
  | same u l => exact .same _ (fun {_ _} h => l (hj h))
  | via h l m a b _ k =>
    exact .via (fun d => h (j d)) (fun {_ _} e => l (hj e)) (fun {_ _} e => m (hj e))
      (fun d => a (j d)) (fun d => b (j d)) k

def Along {x y : Tile G} (e : x = y) (a : StringOf x) : StringOf y := e ▸ a

def Backwards (x : Tile G) (r : Tile K) (t : ∀ w, K w → G w)
    (j : StringOf x → StringOf r) :=
  Ordered j ∧ ∃ e : (Subst.rename t).act r = x,
    (∀ a, Along e (replace (Subst.rename t) (j a)) = a) ∧
    (∀ b, j (Along e (replace (Subst.rename t) b)) = b)

theorem backwards {D : Widths U} {t : ∀ w, K w → G w} (h : Names D x r t) :
    ∃ j, Backwards x r t j := by
  obtain ⟨e,_,_,_,inj,surj,ord⟩ := h
  subst x
  let j := fun a => (surj a).choose
  have s : ∀ a, replace (Subst.rename t) (j a) = a := fun a => (surj a).choose_spec
  refine ⟨j,?_,rfl,s,fun b => inj (s _)⟩
  intro a b u
  exact (ord _ _).mp (by rw [s,s]; exact u)

end
end WeakUnits.Cells.Plane.Tiling
