module
public import WeakUnits.LiftedPointFibre
public import WeakUnits.EquivalenceOnFibres

@[expose] public section

/-! # Detection of objectwise equivalences of cartesian diagrams on their vertex fibres -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {q : Transform X (base S)} {r : Transform Y (base S)}

def assemble (q : Transform X (base S)) (m : Nat) :
    Map (Families.sum fun x : S.obj m => stalk q x) (X.obj m) :=
  ⟨fun t => t.2.val,fun _ _ => rfl⟩

theorem assemble_equiv (q : Transform X (base S)) (m : Nat) : HEquiv (assemble q m) := by
  apply HEquiv.of_trivial
  apply TrivialFibration.of_bijective
  · rintro n ⟨x,t,h⟩ ⟨y,s,k⟩ e
    change t = s at e
    cases e
    have b : x = y := h.symm.trans k
    cases b
    rfl
  exact fun _ x => ⟨⟨(q.val m).app x,x,rfl⟩,rfl⟩

variable (f : Transform X Y) (e : f.thenMap r = q)

theorem on_column (k : Injective q) (l : Injective r)
    (h : ∀ x : S.obj n, HEquiv (atStalk f e x)) : HEquiv (f.val n) :=
  HEquiv.cancel_left (assemble_equiv q n) ((Families.add_equiv h
    (stalk_kan k) (stalk_kan l)).comp (assemble_equiv r n))

theorem on_stalk (k : Injective q) (l : Injective r) (h : HEquiv (f.val n))
    (x : S.obj n) : HEquiv (atStalk f e x) :=
  Over.equiv _ _ (f := f.val n) (g := identity _) (fun t => SmallObject.apply_eq e t) rfl
    (KanObject.to_discrete (object_kan (source_fibrant k) n) (q.val n))
    (KanObject.to_discrete (object_kan (source_fibrant l) n) (r.val n))
    (discrete_kan _) (discrete_kan _) h ⟨identity _,.refl _,.refl _⟩

theorem along_vertex (c : Cartesian q) (d : Cartesian r)
    (h : ∀ z : S.obj 0, HEquiv (atStalk f e z)) (x : S.obj n) :
    HEquiv (atStalk f e x) := by
  let u : Arrow 0 n := Arrow.pick 0
  have w : (atStalk f e x).thenMap (restrict r u (x := x) rfl) =
      (restrict q u (x := x) rfl).thenMap (atStalk f e (S.act u x)) :=
    Map.ext fun t => Subtype.ext (f.natural u t.val).symm
  refine HEquiv.cancel_right (restriction_equiv d u rfl) ?_
  rw [w]
  exact (restriction_equiv c u rfl).comp (h _)

theorem vertex_criterion (k : Injective q) (l : Injective r) (c : Cartesian q) (d : Cartesian r) :
    (∀ n, HEquiv (f.val n)) ↔ ∀ z : S.obj 0, HEquiv (atStalk f e z) :=
  ⟨fun h => on_stalk f e k l (h 0),fun h _ => on_column f e k l (along_vertex f e c d h)⟩

end Total
end
end WeakUnits.Theta.Bisimplex
