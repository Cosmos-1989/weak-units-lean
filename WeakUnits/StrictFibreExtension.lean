module
public import WeakUnits.PrescribedLabels

@[expose] public section

/-! # Strict extension of labels from a cartesian correspondence -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {F : Family D.toSimp (labels V)} {q : Map Y B}
namespace Match
variable (r : Match F q)

theorem injects {t : Tags Y V} (s : Separates q t) :
    ∀ n, Function.Injective (@(embed q (tag r t)).app n) := by
  intro n x y e
  have h : q.app x = q.app y := congrArg (fst (image q (tag r t))).app e
  have k : (label (tag r t)).app x = (label (tag r t)).app y :=
    congrArg (snd (image q (tag r t))).app e
  by_cases u : D.has (q.app x)
  · have v : D.has (q.app y) := h ▸ u
    rw [agree r t x u,agree r t y v] at k
    have a : old r x u = old r y v := pair_ext
      ((base r x u).trans ((Subtype.ext h).trans (base r y v).symm)) k
    exact (new_old r x u).symm.trans ((congrArg (new r) a).trans (new_old r y v))
  have v : ¬D.has (q.app y) := h ▸ u
  have l := (read_label (tag r t) x).symm.trans
    ((congrArg value k).trans (read_label (tag r t) y))
  simp only [tag,dite_eq_right u,dite_eq_right v] at l
  exact s _ _ h l

theorem exact_image (t : Tags Y V) : pull (image q (tag r t)) D.incl = F := by
  apply Sub.ext
  rintro n ⟨b,z⟩
  constructor
  · rintro ⟨y,l,e⟩
    have h : D.has (q.app y) := Eq.mpr (congrArg (@D.has n) l) b.property
    have a : (old r y h).val = (b,z) := Prod.ext ((base r y h).trans (Subtype.ext l))
      ((agree r t y h).symm.trans e)
    exact Eq.mp (congrArg (@F.has n) a) (old r y h).property
  intro h
  let x : F.toSimp.obj n := ⟨(b,z),h⟩
  have k : D.has (q.app (new r x)) :=
    Eq.mpr (congrArg (@D.has n) (new_base r x)) b.property
  exact ⟨new r x,new_base r x,(agree r t _ k).trans (congrArg (snd F).app (old_new r x k))⟩

end Match

theorem sized_family (v : Room V) (F : Family X (labels V)) : Sized V (fst F) :=
  ⟨fun {n} z => v.store n v.blank ((snd F).app z),fun _ _ e h =>
    pair_ext e (v.separate h).2⟩

theorem strict_extension (e : Extends V D.incl (identity _) (fst F)) :
    ∃ G : Family B (labels V), Fills (fst G) ∧ pull G D.incl = F := by
  obtain ⟨Y,q,h,⟨t,s⟩,⟨r⟩⟩ := e
  exact ⟨_,(same_horns (Match.injects r s)).mpr h,Match.exact_image r t⟩

end
end WeakUnits.Pasting.Horn.Classifier
