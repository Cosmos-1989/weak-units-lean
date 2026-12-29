module
public import WeakUnits.PanelExtension

@[expose] public section

/-! # The cofree panel compares to the original family over a fixed simplex -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Positive (Related)
variable {q : Transform X (base S)}

theorem reflect_related {i : Transform Y Z} (h : ∀ m, HEquiv (i.val m))
    (k : InjectiveFibrant X) {a b : Transform Z X}
    (e : Related (i.thenMap a) (i.thenMap b)) : Related a b :=
  (Positive.Entire.into_equiv h k).one (x := a.plain) (y := b.plain) e

theorem local_comparison (k : Injective q) (c : Cartesian q) (x : S.obj n) :
    ∃ (v : Transform (chart q x) (cofree (simplex n) (stalk q x)))
      (w : Transform (cofree (simplex n) (stalk q x)) X),
      v.thenMap (Pre.fst _ _) = pullback.fst _ _ ∧
      w.thenMap q = (Pre.fst _ _).thenMap (baseMap (shape x)) ∧
      Related (v.thenMap w) (pullback.snd _ _) := by
  let a := pullback.snd (baseMap (shape x)) q
  let d := expand (simplex n) (stalk q x)
  let i := trivialize q x
  have l : KanObject (stalk q x) := stalk_kan k x
  have h := trivialize_equiv k c x
  have r := expand_equiv (simplex n) l
  obtain ⟨v,e⟩ := extend_up_to_path h (cofree_fibrant _ l) d
  obtain ⟨w,t⟩ := extend_up_to_path r (source_fibrant k) (i.thenMap a)
  refine ⟨v,w,?_,?_,reflect_related h (source_fibrant k) ((e.post w).trans t)⟩
  · exact rigid_base (reflect_related h (base_fibrant _) (e.post (Pre.fst _ _)))
  apply rigid_base
  apply reflect_related r (base_fibrant _)
  have u : (i.thenMap a).thenMap q = d.thenMap ((Pre.fst _ _).thenMap (baseMap (shape x))) :=
    Transform.ext fun _ _ z => ((i.val _).app z).agree.symm
  exact (t.post q).trans (by rw [u]; exact Related.refl _)

end Total
end
end WeakUnits.Theta.Bisimplex
