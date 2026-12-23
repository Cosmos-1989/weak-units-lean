module
public import WeakUnits.TamCancellation

@[expose] public section

/-! # Restriction to coproduct components before and after discretization -/

namespace WeakUnits.Tamsamani.Recursive
open Transfer
universe u v
variable {n k : Nat} {X Y : Space.{u} n} {I : Type v} {Z W : I → Space.{u} n}
  {p q : Shape n}

namespace Split
variable (S : Split Z X)

def underH : Split (fun i => H (Z i)) (H X) where
  inj i := mapH (S.inj i)
  mono i p k := fun _ _ e => Subtype.ext (S.mono i p k (congrArg Subtype.val e))
  cover := by
    rintro p k ⟨x,h⟩
    obtain ⟨i,y,rfl⟩ := S.cover x
    refine ⟨i,⟨y,?_⟩,rfl⟩
    intro r l a b e s t
    apply S.mono i
    rw [(S.inj i).nat,(S.inj i).nat]
    exact h _ _ e s t
  separate x y e := S.separate x.val y.val (congrArg Subtype.val e)

noncomputable def index (x : X.pt p k) : I := (S.cover x).choose

theorem index_inj (i : I) (x : (Z i).pt p k) : S.index ((S.inj i).app x) = i :=
  S.separate _ x (S.cover ((S.inj i).app x)).choose_spec.choose_spec

theorem index_res {l} (b : Op q p) (s : Delta l k) (x : X.pt p k) :
    S.index (X.res b s x) = S.index x := by
  obtain ⟨i,y,rfl⟩ := S.cover x
  rw [← (S.inj i).nat,index_inj,index_inj]

theorem index_pc {x y : X.pt p 0} (e : cls X x = cls X y) : S.index x = S.index y := by
  have h : Components.Path (edges X p) x y := Quotient.exact e
  clear e
  induction h with
  | step b =>
    obtain ⟨z,rfl,rfl⟩ := b
    exact (S.index_res _ _ z).trans (S.index_res _ _ z).symm
  | rev _ h => exact h.symm
  | concat _ _ a b => exact a.trans b

theorem pc_mono (i : I) (p : Shape n) : Function.Injective (pcMap (S.inj i) p) := by
  intro a b e
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨r,h⟩ := Essential.retract S i ((Z i).res (Op.first p) (Delta.ident 0) x)
  have ret (c : Pc (Z i) p) : pcMap r p (pcMap (S.inj i) p c) = c :=
    Quotient.inductionOn c fun y => congrArg (cls _) (h y)
  exact (ret _).symm.trans ((congrArg (pcMap r p) e).trans (ret _))

def underDiscrete : Split (fun i => discrete (Z i)) (discrete X) where
  inj i := discreteMap (S.inj i)
  mono i p _ := S.pc_mono i p
  cover := by
    intro p k c
    induction c using Quotient.inductionOn with
    | _ x =>
      obtain ⟨i,y,rfl⟩ := S.cover x
      exact ⟨i,cls _ y,rfl⟩
  separate := by
    intro i j p k a b e
    induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
        exact (S.index_inj i x).symm.trans
          ((S.index_pc (x := (S.inj i).app x) (y := (S.inj j).app y) e).trans (S.index_inj j y))

def underD : Split (fun i => D (Z i)) (D X) := S.underH.underDiscrete

end Split

namespace Essential
theorem fibre_sum_iff (S : Split Z X) (R : Split W Y)
    (f : ∀ i, Hom (Z i) (W i)) (g : Hom X Y)
    (sq : ∀ i {p k} (x : (Z i).pt p k), g.app ((S.inj i).app x) =
      (R.inj i).app ((f i).app x)) :
    (∀ i, FibreDK (f i)) ↔ FibreDK g := by
  simp only [detect]
  apply sum_iff S.underD R.underD
  intro i p k c
  induction c using Quotient.inductionOn with
  | _ x => exact congrArg (cls _) (Subtype.ext (sq i x.val))

end Essential
end WeakUnits.Tamsamani.Recursive
