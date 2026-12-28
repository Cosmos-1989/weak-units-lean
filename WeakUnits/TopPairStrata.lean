module
public import WeakUnits.TopPairLabels

@[expose] public section

/-! # A disjoint union decomposition at the top globe in every simplicial degree -/

namespace WeakUnits.Theta.TopPair
open Site Collapse Pasting
noncomputable section
variable {n k m : Nat} {N M : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform M.const (U.pull (Reduction.top n).i))

abbrev total := (assigned a).obj (topGlobe (n+1)).obj
abbrev stratum (p : TopPair N) := (topRim n).fibre T (labelled p a)

def tag (t : (total a).obj k) : TopPair N := decode (Pair.right t)

theorem value_at (t : (total a).obj k) :
    ∀ e, (T.act ((topRim n).face e)).app (Pair.left t) =
      (T.obj _).constant ((labelled (tag a t) a).side e) k := by
  have r := ((topRim n).match_iff (K := N.pull (Reduction.top n).r)
    ((Reduction.top n).extend a) (Pair.right t) (Pair.left t)).mp (Pair.agree t)
  unfold labelled tag decode
  rw [raise_descend]
  exact r

def sectionAt (t : (total a).obj k) : (stratum a (tag a t)).obj k :=
  ⟨Pair.left t,value_at a t⟩

def includeAt (p : TopPair N) : Map (stratum a p) (total a) where
  app := fun t => ⟨t.val,label p,by
    apply ((topRim n).match_iff (K := N.pull (Reduction.top n).r)
      ((Reduction.top n).extend a) (label p) t.val).mpr
    unfold label
    rw [(topRim n).pair_bound]
    exact t.property⟩
  natural := fun _ _ => Pair.ext rfl rfl

theorem tag_include (p : TopPair N) (t : (stratum a p).obj k) :
    tag a ((includeAt a p).app t) = p := decode_label p

theorem cover (t : (total a).obj k) :
    (includeAt a (tag a t)).app (sectionAt a t) = t := Pair.ext rfl (label_decode (Pair.right t))

theorem separate {p q : TopPair N} (s : (stratum a p).obj k) (t : (stratum a q).obj k)
    (e : (includeAt a p).app s = (includeAt a q).app t) : p = q :=
  (tag_include _ _ _).symm.trans ((congrArg (tag a) e).trans (tag_include _ _ _))

theorem include_one (p : TopPair N) (k) : Function.Injective (@(includeAt a p).app k) :=
  fun _ _ e => Subtype.ext (congrArg Pair.left e)

theorem detect {L : Simp} {f g : Map (total a) L}
    (h : ∀ p : TopPair N, (includeAt a p).thenMap f = (includeAt a p).thenMap g) :
    f = g := by
  apply Map.ext
  intro k t
  conv => lhs; rw [← cover a t]
  exact (congrArg (fun v => Map.app v (sectionAt a t)) (h (tag a t))).trans
    (congrArg g.app (cover a t))

end
end WeakUnits.Theta.TopPair
