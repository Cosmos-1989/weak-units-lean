module
public import WeakUnits.StrictMaps
public import WeakUnits.CompositionWitnesses

@[expose] public section

/-! # Morphisms of strictly composable families and restriction to chosen layers -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

namespace Choice
variable {L : Layer S} {M : Layer T}

def embed (Q : Choice L) : Step (FaceMap.ident S) Q.layer L :=
  ⟨Q.val,fun h => Q.value h⟩

def restrict (P : Choice L) (Q : Choice M) (m : Step f L M)
    (r : ∀ a, P.X a → Q.X (f.map a))
    (e : ∀ a x, Q.val _ (r a x) = m.val a (P.val a x)) : Step f P.layer Q.layer where
  val := r
  mult := by
    intro i a b c h x y
    change r c (P.mul h x y) = Q.mul (f.joint h) _ _
    apply Q.one
    erw [e,P.value,Q.value,e,e]
    exact m.mult h _ _

theorem generated_map {u : ∀ a, L.X a → Prop} {v : ∀ a, M.X a → Prop}
    (m : Step f L M) (k : ∀ a x, u a x → v (f.map a) (m.val a x))
    {a} {x} (h : Generated u a x) : Generated v (f.map a) (m.val a x) := by
  induction h with
  | atom w => exact .atom (k _ _ w)
  | mul p _ _ l r =>
    rw [m.mult]
    exact .mul (f.joint p) l r

def onGenerated {u : ∀ a, L.X a → Prop} {v : ∀ a, M.X a → Prop}
    (m : Step f L M) (k : ∀ a x, u a x → v (f.map a) (m.val a x)) :
    Step f (generated u).layer (generated v).layer :=
  restrict _ _ m (fun _ x => ⟨m.val _ x.val,generated_map m k x.property⟩) (fun _ _ => rfl)

end Choice

namespace Family
structure Morphism (f : FaceMap S T) (F : Family S n) (G : Family T n) where
  app : ∀ a, NatMap (F.nerve a) (G.nerve (f.map a))
  preserves : ∀ {x i a b c} (p : S.P i a b c) (s : (F.nerve a).obj x) t,
    (app c).app (F.act p s t) = G.act (f.joint p) ((app a).app s) ((app b).app t)

def Morphism.vertex {F : Family S n} {G : Family T n} (m : Morphism f F G) :
    Step f F.vertices G.vertices :=
  ⟨fun a => (m.app a).app,fun p => m.preserves p⟩

def Morphism.start {K L : SetPre (theta n)} {h : StrictSegal (Support.thetaSystem n) K}
    {k : StrictSegal (Support.thetaSystem n) L} (p : NatMap K L) :
    Morphism (FaceMap.ident initial) (Family.start K h) (Family.start L k) :=
  ⟨fun _ => p,fun f => False.elim f⟩
end Family
end
end WeakUnits.Cells
