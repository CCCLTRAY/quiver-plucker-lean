import Frames

/-! A tangent vector of a direct sum need not come from one arc.
    We prove generation by velocities of invariant graphs in the full chart. -/
namespace Plucker
open Lean.Grind
set_option autoImplicit false
variable {K : Type} [CommRing K] {Q : Shape} {U W A : Rep Q K}

-- An additive decomposition of the identity into maps through rigid objects.
-- A direct sum gives these maps by projection and inclusion.
inductive ThroughRigid (U : Rep Q K) : Family U U → Prop where
  | zero (d : Family U U) (hd : ∀ i x, (d i).run x = fun _ => 0) : ThroughRigid U d
  | piece (A : Rep Q K) (rig : Rigid A) (p : Family U A) (j : Family A U)
      (hp : Hom (A:=U) (W:=A) p) (hj : Hom (A:=A) (W:=U) j) :
      ThroughRigid U (fun i => (j i).comp (p i))
  | plus {a b c : Family U U} (ha : ThroughRigid U a) (hb : ThroughRigid U b)
      (sum : ∀ i x, (c i).run x = addV ((a i).run x) ((b i).run x)) :
      ThroughRigid U c

abbrev Curve (U W : Rep Q K) :=
  ∀ i, Series K (U.dim i) → Series K (W.dim i)

-- Invariance is imposed on every series input in the original chart U ⊕ W.
def Velocity (U W : Rep Q K) (beta : Cross W U) (v : Family U W) : Prop :=
  ∃ (A : Rep Q K) (p : Family U A) (h : Family A A) (f : Family A W),
    let g : Curve U W := fun i x => graph (h i) (f i) (fun n => (p i).run (x n))
    (∀ i x, g i x 0 = (fun _ => 0) ∧ g i x 1 = (v i).run (x 0)) ∧
    ∀ e (x : Series K (U.dim (Q.src e))),
      let y := g (Q.src e) x
      let z := fun n => addV ((U.arr e).run (x n)) ((beta e).run (y n))
      (fun n => (W.arr e).run (y n)) = g (Q.dst e) z

theorem summandArc (beta : Cross W U) (rig : Rigid A)
    (p : Family U A) (hp : Hom (A:=U) (W:=A) p)
    (f : Family A W) (hf : Hom (A:=A) (W:=W) f) :
    Velocity U W beta (fun i => (f i).comp (p i)) := by
  let bp : Cross W A := fun e => (p (Q.dst e)).comp (beta e)
  obtain ⟨h,hh⟩ := arc (A:=A) (W:=W) rig bp f hf
  refine ⟨A,p,h,f,?_,?_⟩
  · intro i x
    exact derivative _ _ (fun n => (p i).run (x n))
  · intro e x y z
    have hproj : (fun n => (p (Q.dst e)).run (z n)) =
        fun n => addV ((A.arr e).run ((p (Q.src e)).run (x n))) ((bp e).run (y n)) := by
      funext n
      dsimp only [z,bp,Lin.comp]
      rw [Lin.add,hp e (x n)]
    dsimp only
    rw [hproj]
    exact hh e (fun n => (p (Q.src e)).run (x n))

-- First-order invariance is necessary for every such velocity.
theorem velocityHom {beta : Cross W U} {v : Family U W} (hv : Velocity U W beta v) :
    Hom (A:=U) (W:=W) v := by
  obtain ⟨A,p,l,f,hg,h⟩ := hv
  intro e x
  have eq := congrFun (h e (fun _ => x)) 1
  rw [(hg _ _).2, (hg _ _).2, (hg _ _).1, linZero] at eq
  have hz (a : Vec K (U.dim (Q.dst e))) : addV a (fun _ => 0) = a := by
    funext i
    simp only [addV]
    grind
  rw [hz] at eq
  exact eq

-- Universal form of additive generation. T can be any additive collection
-- of maps containing the derivatives of these invariant graphs.
theorem tangentSpan (beta : Cross W U) (d : Family U U) (hd : ThroughRigid U d)
    (one : ∀ i x, (d i).run x = x)
    (T : Family U W → Prop)
    (zero : ∀ v, (∀ i x, (v i).run x = fun _ => 0) → T v)
    (add : ∀ a b c, T a → T b →
      (∀ i x, (c i).run x = addV ((a i).run x) ((b i).run x)) → T c)
    (curves : ∀ v, Velocity U W beta v → T v)
    (f : Family U W) (hf : Hom (A:=U) (W:=W) f) : T f := by
  have aux (u : Family U U) (hu : ThroughRigid U u) :
      T (fun i => (f i).comp (u i)) := by
    induction hu with
    | zero u h =>
      apply zero
      intro i x
      simp only [Lin.comp,h,linZero]
    | piece A rig p j hp hj =>
      apply curves
      apply summandArc (A:=A) beta rig p hp (fun i => (f i).comp (j i))
      intro e x
      simp only [Lin.comp,hf e,hj e]
    | plus ha hb h ia ib =>
      apply add _ _ _ ia ib
      intro i x
      simp only [Lin.comp,h,Lin.add]
  have eq : (fun i => (f i).comp (d i)) = f := by
    funext i
    cases h : f i with
    | mk run a m =>
      simp only [Lin.comp]
      congr
      funext x
      simp only [one]
  exact eq ▸ aux d hd

inductive Span (U W : Rep Q K) (beta : Cross W U) : Family U W → Prop where
  | zero (v : Family U W) (hv : ∀ i x, (v i).run x = fun _ => 0) : Span U W beta v
  | arc (v : Family U W) (hv : Velocity U W beta v) : Span U W beta v
  | add (a b c : Family U W) (ha : Span U W beta a) (hb : Span U W beta b)
      (sum : ∀ i x, (c i).run x = addV ((a i).run x) ((b i).run x)) : Span U W beta c

theorem tangent (beta : Cross W U) (d : Family U U) (hd : ThroughRigid U d)
    (one : ∀ i x, (d i).run x = x) (f : Family U W) :
    Span U W beta f ↔ Hom (A:=U) (W:=W) f := by
  constructor
  · intro h
    induction h with
    | zero v hv =>
      intro e x
      simp only [hv,linZero]
    | arc v hv => exact velocityHom hv
    | add a b c ha hb sum ia ib =>
      intro e x
      simp only [sum,Lin.add,ia e,ib e]
  · exact tangentSpan beta d hd one (Span U W beta) Span.zero Span.add Span.arc f
end Plucker
