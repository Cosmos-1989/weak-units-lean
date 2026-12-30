module
public import WeakUnits.StringSubstitutionSquare

@[expose] public section

/-! # Changing occurrence names gives an isomorphism on the entire nerve -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
def stringNerve (x : Tile G) := Bar.nerve (stringCategory x)

theorem changeOrdered {t : ∀ w, K w → G w} (e : (Subst.rename t).act r = x) :
    Ordered (fun a => Along e (replace (Subst.rename t) a)) := by
  subst x
  intro a b p
  exact compatible _ p

theorem name_iso {t : ∀ w, K w → G w} {j : StringOf x → StringOf r} (q : Backwards x r t j) :
    ∃ (i : Pasting.SimpIso (stringNerve x) (stringNerve r)) (e : (Subst.rename t).act r = x),
      i.to = Bar.induced (stringMap q.1) ∧ i.inv = Bar.induced (stringMap (changeOrdered e)) := by
  obtain ⟨e,a,b⟩ := q.2
  let F := stringMap q.1
  let H := stringMap (changeOrdered e)
  have l : Bar.seq F H = Bar.ident _ :=
    into_thin (by intro i j u v; cases u; cases v; rfl) a
  have k : Bar.seq H F = Bar.ident _ :=
    into_thin (by intro i j u v; cases u; cases v; rfl) b
  exact ⟨Pasting.Integral.isoOfInverse F H l k,e,rfl,rfl⟩

end
end WeakUnits.Cells.Plane.Tiling
