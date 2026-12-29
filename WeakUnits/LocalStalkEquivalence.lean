module
public import WeakUnits.LocalFamilyReplacement

@[expose] public section

/-! # Detect local systems and equivalences by individual simplex fibres -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Positive.Row (replace replace_equiv replace_natural fibrantMap fibrantModel replace_fibrant)
variable {q : Transform X (base S)} {r : Transform Y (base S)}

theorem stalk_criterion (f : Transform X Y) (e : f.thenMap r = q)
    (k : Columns X) (l : Columns Y) (n : Nat) :
    HEquiv (f.val n) ↔ ∀ x : S.obj n, HEquiv (atStalk f e x) := by
  constructor
  · intro h x
    exact Over.equiv _ _ (f := f.val n) (g := identity _) (fun t => SmallObject.apply_eq e t)
      rfl (KanObject.to_discrete (k n) (q.val n)) (KanObject.to_discrete (l n) (r.val n))
      (discrete_kan _) (discrete_kan _) h ⟨identity _,.refl _,.refl _⟩
  intro h
  exact HEquiv.cancel_left (assemble_equiv q n) ((Families.add_equiv h
    ((columns_iff q).mp k n) ((columns_iff r).mp l n)).comp (assemble_equiv r n))

theorem local_iff (f : Transform X Y) (e : f.thenMap r = q)
    (w : ∀ n (x : S.obj n), HEquiv (atStalk f e x)) : Local q ↔ Local r := by
  have d {m n} (u : Arrow m n) (x : S.obj n) :
      (atStalk f e x).thenMap (restrict r u (x := x) rfl) =
        (restrict q u (x := x) rfl).thenMap (atStalk f e (S.act u x)) :=
    Map.ext fun y => Subtype.ext (f.natural u y.val).symm
  constructor
  · intro h m n u x
    apply HEquiv.cancel_left (w n x)
    rw [d]
    exact (h u x).comp (w _ _)
  intro h m n u x
  apply HEquiv.cancel_right (w m (S.act u x))
  rw [← d]
  exact (w _ _).comp (h u x)

theorem cover_cartesian (k : Columns X) : Local q ↔ Cartesian (cover q) :=
  (local_iff (replace X) (covers q) (fun _ => cover_at q k)).trans
    (cartesian_iff (cover_injective q k)).symm

end Total
end
end WeakUnits.Theta.Bisimplex
