module
public import WeakUnits.WeightedLocalPair
public import WeakUnits.PuncturedSegal

@[expose] public section

/-! # The punctured indexing order, the actual active operators and both colimit legs -/
namespace WeakUnits.Theta.Weights
open Site Collapse Attachment
noncomputable section
variable {n : Nat} {N : SetPre (theta n)} {A : Part N}
  (W : Weights A) {r : N.obj (topGlobe n).obj} (a : ¬ A.has r)
  {x y : (theta n).Obj}
variable (s : Erasure.Suitable A)

def charts : Presentation (Support.thetaSystem n) (W.earlier r) (Fibre.proper N r) :=
  (Fibre.model W a (s.rigid ⟨r,a⟩) (s.preserves ⟨r,a⟩)
    (CutMaps.OrderIso.refl _)).presentation W a (s.finite ⟨r,a⟩)

def punctured : Presentation (Support.thetaSystem n) (W.L r) (Fibre.proper N r) :=
  (LocalPair.excision (W.earlier r)).presentation (W.charts a s)

variable (i j : (Fibre.proper N r).Obj)

theorem chart_value : LocalPair.label ((W.punctured a s).label i) =
    (W.presentation a i.val).label :=
  (LocalPair.excision (W.earlier r)).chart_value (W.charts a s) i

theorem chart_name : (W.punctured a s).label i =
    LocalPair.inject (W.presentation a i.val) ((theta n).unit _) :=
  LocalPair.separates ((W.punctured a s).fresh i)
    ((W.chart_value a s i).trans ((W.expanded r).ident _).symm)

theorem augmentation (f : (theta n).hom x i.val.shape) :
    (W.M r).res f ((W.punctured a s).label i) =
      LocalPair.inject (W.presentation a i.val) f := by
  rw [W.chart_name a s i]
  exact congrArg (LocalPair.inject (W.presentation a i.val)) ((theta n).right f)

theorem operator_eq (f : (theta n).hom i.val.shape j.val.shape)
    (u : (Support.thetaSystem n).active f) (e : N.res f j.val.label = i.val.label) :
    (W.punctured a s).operator (i := i) (j := j) ⟨f,u,e⟩ = f := by
  apply Presentation.canonical _ (thetaClosed n)
  refine (W.augmentation a s j f).trans (Eq.trans ?_ (W.chart_name a s i).symm)
  let g : (index (W.earlier r)).Hom (W.presentation a i.val) (W.presentation a j.val) :=
    ⟨f,Subtype.ext e⟩
  exact ((LocalPair.relation g ((theta n).unit _)).trans
    (congrArg (LocalPair.inject (W.presentation a j.val)) ((theta n).left f))).symm

end
end WeakUnits.Theta.Weights
