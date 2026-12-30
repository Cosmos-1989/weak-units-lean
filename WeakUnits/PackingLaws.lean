module
public import WeakUnits.PackingComputations

@[expose] public section

/-! # Associativity and interchange of the full reconstructed layer -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
variable (P : Data S (towers k L U) s) {X Y : Shape (theta n)} {t u : (theta n).Obj}
variable {A D E F G H I J K : (layer P).Ends}
theorem assoc (ab : (layer P).next.P i A D E) (ec : (layer P).next.P i E F G)
    (bc : (layer P).next.P i D F H) (ah : (layer P).next.P i A H G)
    (x : label P t A) (y : label P t D) (z : label P t F) :
    combine P ec (combine P ab x y) z = combine P ah x (combine P bc y z) := by
  by_cases l : i.val < d
  · apply bead_inj P
    rw [via_beads P ec l, via_beads P ab l, via_beads P ah l, via_beads P bc l]
    exact (P.laws _).1 (project P ab l) (project P ec l)
      (project P bc l) (project P ah l) _ _ _
  cases ab with
  | low p => exact (l (S.below p)).elim
  | @top hi a u v w =>
    cases bc with
    | low q => exact (l (S.below q)).elim
    | top _ _ _ z' =>
      have e := (layer P).next.unique ec (Layer.Join.top hi u w z')
      subst G
      erw [top_rule P hi,top_rule P hi,top_rule P hi,top_rule P hi]
      exact ((U a).system.atShape t).laws.1 (high k _ _ _) (high k _ _ _)
        (high k _ _ _) (high k _ _ _) _ _ _

theorem rectangle (ij : i < j) (ab : (layer P).next.P j A D E) (cd : (layer P).next.P j F G H)
    (ef : (layer P).next.P i E H K) (ac : (layer P).next.P i A F I)
    (bd' : (layer P).next.P i D G J) (gh : (layer P).next.P j I J K)
    (x : label P t A) (y : label P t D) (z : label P t F) (w : label P t G) :
    combine P ef (combine P ab x y) (combine P cd z w) =
      combine P gh (combine P ac x z) (combine P bd' y w) := by
  have l : i.val < d := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ ((layer P).next.below ab))
  by_cases m : j.val < d
  · apply bead_inj P
    rw [via_beads P ef l,via_beads P ab m,via_beads P cd m,via_beads P gh m,
      via_beads P ac l,via_beads P bd' l]
    exact (P.laws _).2 ij (project P ab m) (project P cd m) (project P ef l)
      (project P ac l) (project P bd' l) (project P gh m) _ _ _ _
  cases ab with
  | low p => exact (m (S.below p)).elim
  | top hi u v w' =>
    cases cd with
    | low q => exact (m (S.below q)).elim
    | top _ r s t' =>
      cases ac with
      | top e => exact (Nat.ne_of_lt l e).elim
      | low p =>
        cases bd' with
        | top e => exact (Nat.ne_of_lt l e).elim
        | low q =>
          cases S.unique p q
          have e := (layer P).next.unique ef (low p u w' r t')
          subst K
          erw [top_rule P hi,top_rule P hi,low_rule,low_rule,low_rule,top_rule P hi]
          exact interchange P p x y z w

end
end WeakUnits.Cells.Native.Pack
