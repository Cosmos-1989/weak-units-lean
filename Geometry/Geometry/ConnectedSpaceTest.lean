module
public import Geometry.PresentationSpaces
public import Geometry.OrdinaryBarNerve

@[expose] public section

/-! # Recover the ordinary labelled presentation category at each height -/

namespace WeakUnits.Geometry.ConnectedTest
open CategoryTheory
open Theta Theta.Positive Theta.Positive.Rect
open Cells Cells.Native
noncomputable section
variable {n d : Nat} {B I : Type} {S : Signature B d}

/-- Endpoint preservation is required at every crossed slot. -/
def active : ∀ n, ∀ {x y : (theta n).Obj}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, y, f =>
    ((Theta.Hom.outer f).first = 0 ∧ (Theta.Hom.outer f).last = Shape.len y) ∧
      ∀ i j h, active n (Theta.Hom.inner f i j h)

/-- A globe has at most one slot at each level. -/
def globe : ∀ n, (theta n).Obj → Prop :=
  Nat.rec (motive := fun n => (theta n).Obj → Prop) (fun _ => True)
    (fun _ prev x => Nat.le (Shape.len x) (Nat.succ Nat.zero) ∧ ∀ i, prev (Shape.slot x i))

/-- The labels on the top globe include the named generators. -/
structure Frame (S : Signature B d) (n : Nat) (I : Type) where
  labels : Native.System S (site n)
  disk : (theta n).Obj
  name : I → Sigma (labels.atShape disk).X

def start (S : Signature B d) (G : B → Type) : Frame S 0 (Sigma G) where
  labels := Native.constant (free S G) (site 0)
  disk := ()
  name i := ⟨i.1,includeGen S i.2⟩

/-- One nerve step. The product and restriction on each shape are fixed,
and a generator becomes the corresponding one-column diagram. -/
def builds {A : Layer S} (h : d < 4) (N : Frame A.next n I) (M : Frame S (n+1) I) : Prop :=
  M.disk = Theta.Collapse.Wreath.susp N.disk ∧
  (∀ X : Shape (theta n), M.labels.atShape X = Native.String.layer N.labels X) ∧
  (∀ {X Y : Shape (theta n)} (g : Theta.Hom X Y) (q : (site (n+1)).has g) (a : B),
    HEq ((M.labels.pull g q).val a) (Native.String.along (N := N.labels) (a := a) h g q)) ∧
  ∀ i, HEq (M.name i) (Sigma.mk (β := (Native.String.layer N.labels
    (Theta.Collapse.Wreath.susp N.disk)).X) (N.name i).1.wall
      (Native.String.bead (N := N.labels) (N.name i).2))

/-- The specified nerve step is unique, including its restrictions and generator names. -/
def stage {A : Layer S} (h : d < 4) (N : Frame A.next n I) (M : Frame S (n+1) I) : Prop :=
  builds (A := A) h N M ∧ ∀ M', builds (A := A) h N M' → M' = M

variable (M : Frame Cells.initial.{0} n I)
abbrev Word := (M.labels.atShape M.disk).X PUnit.unit

/-- A pure tree of full height, excluding the globe, with prescribed total
composite along the active principal arrow. -/
structure View (p : Word M) where
  shape : (theta n).Obj
  pure : Pure n shape
  tall : Tall n shape
  puncture : ¬ globe n shape
  label : (M.labels.atShape shape).X PUnit.unit
  total : ∀ f : (theta n).hom M.disk shape, ∀ q : (site n).has f,
    active n f → (M.labels.pull f q).val PUnit.unit label = p

/-- Every positive active refinement over the labels is an arrow. -/
def Refines {p : Word M} (u v : View M p) :=
  { f : (theta n).hom u.shape v.shape // active n f ∧
    ∃ q : (site n).has f, (M.labels.pull f q).val PUnit.unit v.label = u.label }

/-- Presentations are indexed bijectively on objects and on every hom set,
with identities and composition given by the actual wreath operators. -/
def connected : Prop :=
  ∀ p : Word M, (¬ ∃ i, (M.name i).2 = p) →
    ∃ (C : Type) (_ : SmallCategory C) (e : View M p ≃ C)
      (a : ∀ u v : View M p, (e u ⟶ e v) ≃ Refines M u v),
      (∀ u, (a u u (𝟙 (e u))).val = (theta n).unit u.shape) ∧
      (∀ u v w (f : e u ⟶ e v) (g : e v ⟶ e w),
        (a u w (f ≫ g)).val = (theta n).mul (a u v f).val (a v w g).val) ∧
      PathConnectedSpace (SSet.toTop.obj (CategoryTheory.nerve C)) ∧
      (n = 1 → ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve C)))

open Theta.Collapse Theta.Positive.PureSite
open Cells.Native.Diagram Cells.Native.FreeSource
open Theta.Positive.PureSite.Term (presentations Presentation)

private theorem active_iff (n : Nat) {x y : (theta n).Obj} (f : (theta n).hom x y) :
    active n f ↔ (Support.thetaSystem n).active f := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun h => ih (Theta.Hom.inner f i j h))

private theorem globe_iff (n : Nat) (x : (theta n).Obj) :
    globe n x ↔ (Support.thetaSystem n).globe x := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact and_congr Iff.rfl (forall_congr' fun i => ih (Shape.slot x i))

private def frame {N : Native.System S (site n)} (L : Alphabet N I) : Frame S n I :=
  ⟨N,(topGlobe n).obj,L.name⟩

private theorem builds_unique {A : Layer S} {h : d < 4}
    {N : Frame A.next n I} {M M' : Frame S (n+1) I}
    (b : builds (A := A) h N M) (c : builds (A := A) h N M') : M = M' := by
  have labels : M.labels = M'.labels := by
    suffices ∀ U V : Native.System S (site (n+1)), U.atShape = V.atShape →
        (∀ {X Y : Shape (theta n)} (g : Theta.Hom X Y) (q : (site (n+1)).has g) (a : B),
          HEq ((U.pull g q).val a) ((V.pull g q).val a)) → U = V from
      this _ _ (funext (fun X => (b.2.1 X).trans (c.2.1 X).symm))
        (fun g q a => (b.2.2.1 g q a).trans (c.2.2.1 g q a).symm)
    rintro ⟨d,p,_,_⟩ ⟨e,q,_,_⟩ eq hp
    dsimp only at eq hp
    cases eq
    have ep : @p = @q := by
      funext X Y g t
      exact Cells.Step.ext fun a => congrFun (eq_of_heq (hp g t a))
    cases ep
    rfl
  have disk := b.1.trans c.1.symm
  have names : ∀ i, HEq (M.name i) (M'.name i) := fun i =>
    (b.2.2.2 i).trans (c.2.2.2 i).symm
  cases M
  cases M'
  dsimp only at labels disk names
  cases labels
  cases disk
  cases funext (fun i => eq_of_heq (names i))
  rfl

private theorem growth {A : Layer S} {N : Native.System A.next (site n)}
    (h : d < 4) (L : Alphabet N I) :
    stage (A := A) h (frame L) (frame (L.step h)) := by
  have b : builds (A := A) h (frame L) (frame (L.step h)) :=
    ⟨rfl,fun _ => rfl,fun _ _ _ => HEq.rfl,fun _ => HEq.rfl⟩
  exact ⟨b,fun _ c => builds_unique c b⟩

variable {N : Native.System Cells.initial.{0} (site n)}
    (L : Alphabet N I) (p : Alphabet.Word N)

/-- The principal arrow is active and unique. -/
private def decode (u : View (frame L) p) : Presentation p :=
  ⟨some ⟨u.shape,u.pure⟩,(tall_iff n _).mp u.tall,
    fun h => u.puncture ((globe_iff n _).mpr h),u.label,
    u.total ((topGlobe n).arrow _) (principal_mem n u.pure u.tall)
      ((active_iff n _).mpr ((topGlobe n).active _))⟩

private def encode : Presentation p → View (frame L) p
  | ⟨none,h,_,_,_⟩ => (h trivial).elim
  | ⟨some x,h,k,s,v⟩ =>
    ⟨x.val,x.property,(tall_iff n _).mpr h,fun r => k ((globe_iff n _).mp r),s,by
      intro f q a
      have w : f = (topGlobe n).arrow x.val := thetaGlobeActiveEq n (topGlobe n).globe
        ((active_iff n f).mp a) ((topGlobe n).active _)
      subst f
      exact v⟩

private def objectsEquiv : View (frame L) p ≃ Categories.Object (presentations p) where
  toFun v := ⟨decode L p v⟩
  invFun v := encode L p v.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨(_|x),h,_,_,_⟩⟩
    · exact (h trivial).elim
    rfl

private def arrowsEquiv (u v : View (frame L) p) :
    (objectsEquiv L p u ⟶ objectsEquiv L p v) ≃ Refines (frame L) u v where
  toFun f := ⟨f.val.val,(active_iff n _).mpr f.property.1,f.val.property,f.property.2⟩
  invFun f :=
    ⟨⟨f.val,f.property.2.choose⟩,(active_iff n _).mp f.property.1,f.property.2.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private theorem transport
    (a : ∀ p : Alphabet.Word N, ¬ L.generated p →
      PathConnectedSpace (Geometry.space (Bar.nerve (presentations p))))
    (b : n = 1 → ∀ p : Alphabet.Word N, ¬ L.generated p →
      ContractibleSpace (Geometry.space (Bar.nerve (presentations p)))) :
    connected (frame L) := by
  intro p h
  change Alphabet.Word N at p
  change ¬ L.generated p at h
  let _ := a p h
  let j := Categories.barSpace (presentations p)
  refine ⟨Categories.Object (presentations p),inferInstance,objectsEquiv L p,arrowsEquiv L p,
    fun _ => rfl,fun _ _ _ _ _ => rfl,j.pathConnectedSpace,?_⟩
  intro r
  let _ := b r p h
  exact j.symm.contractibleSpace

/-- Lemma 9.1. No choice of a binary expression or common refinement is assumed. -/
theorem connected_space :
    (∀ {O : Type} (E : (objects O).Ends → Type),
      ∃ A : Frame Cells.initial.{0} 1 (Sigma E),
        stage (A := objects O) (by decide) (start (objects O).next E) A ∧ connected A) ∧
    (∀ {O : Type} {U : Layer (objects O).next} (G : U.Ends → Type),
      ∃ (A : Frame (objects O).next 1 (Sigma G)) (B : Frame Cells.initial.{0} 2 (Sigma G)),
        stage (A := U) (by decide) (start U.next G) A ∧
        stage (A := objects O) (by decide) A B ∧ connected B) ∧
    ∀ {O : Type} {U : Layer (objects O).next} {V : Layer U.next} (G : V.Ends → Type),
      ∃ (A : Frame U.next 1 (Sigma G)) (B : Frame (objects O).next 2 (Sigma G))
        (C : Frame Cells.initial.{0} 3 (Sigma G)),
        stage (A := V) (by decide) (start V.next G) A ∧
        stage (A := U) (by decide) A B ∧
        stage (A := objects O) (by decide) B C ∧ connected C := by
  obtain ⟨a,b,c⟩ := Geometry.lemma_9_1
  refine ⟨?_,?_,?_⟩
  · intro O E
    exact ⟨frame (letters₁ E),growth (A := objects O) (by decide) (Alphabet.base _ E),
      transport _ (fun p h => (a E p h).1) (fun _ p h => (a E p h).2)⟩
  · intro O U G
    let F := (Alphabet.base U.next G).step (by decide)
    exact ⟨frame F,frame (letters₂ G),growth (A := U) (by decide) (Alphabet.base _ G),
      growth (A := objects O) (by decide) F,transport _ (b G) (fun e => nomatch e)⟩
  intro O U V G
  let F := (Alphabet.base V.next G).step (by decide)
  let H := F.step (by decide)
  exact ⟨frame F,frame H,frame (letters₃ G),growth (A := V) (by decide) (Alphabet.base _ G),
    growth (A := U) (by decide) F,growth (A := objects O) (by decide) H,
    transport _ (c G) (fun e => nomatch e)⟩

end
end WeakUnits.Geometry.ConnectedTest
