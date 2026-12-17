module
public import Proofs.weierstrass_torsion_finiteness
public import Proofs.weierstrass_curve_equiv

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial

section Stable

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem alg_indep_shift_by_nat {ι : Type} {v : ι → E}
    (boolean_component_weight : AlgebraicIndependent K v) (n : ℕ) : AlgebraicIndependent K fun i ↦ v i + n := by
  let shift (m : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval fun i ↦ X i + C m
  have hinv : Function.LeftInverse (shift (-n)) (shift n) := fun p ↦ by
    rw [← AlgHom.comp_apply, show (shift (-n)).comp (shift n) = AlgHom.id K _ from
      algHom_ext fun i ↦ by simp [shift]]
    rfl
  rw [algebraicIndependent_iff_injective_aeval] at boolean_component_weight ⊢
  have : aeval (fun i ↦ v i + n) = (aeval v).comp (shift n) :=
    algHom_ext fun i ↦ by simp [shift]
  rw [this]
  exact boolean_component_weight.comp hinv.injective

private theorem alg_closed_shift_automorphism [IsAlgClosed E] {B : Set E}
    (hB : IsTranscendenceBasis K ((↑) : B → E)) (n : ℕ) :
    ∃ f : E →ₐ[K] E, ∀ b ∈ B, f b = b + n := by
  have := hB.isAlgebraic_field
  let L := IntermediateField.adjoin K (Set.range ((↑) : B → E))
  let g : L →ₐ[K] E := (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial B K))
      (algebraicIndependent_iff_injective_aeval.1
        (alg_indep_shift_by_nat hB.1 n))).comp hB.1.aevalEquivField.symm.toAlgHom
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (L := L) (M := E) (E := E) g
  refine ⟨f, fun b hb ↦ ?_⟩
  have hbL : (⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ : L) =
      hB.1.aevalEquivField
        (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) (X ⟨b, hb⟩)) :=
    Subtype.ext (by rw [hB.1.aevalEquivField_algebraMap_apply_coe, aeval_X])
  have hfb : f b = g ⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ := by
    rw [← hf]
    rfl
  rw [hfb, hbL]
  simp [g, IsFractionRing.lift_algebraMap]

private theorem finite_invariant_set_algebraic [IsAlgClosed E] [CharZero E] {S : Set E}
    (hS : S.Finite) (h_patch : ∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) {x : E} (hx : x ∈ S) :
    IsAlgebraic K x := by
  by_contra hxt
  have hind : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).2 hxt
  obtain ⟨B, hxB, hB⟩ := exists_isTranscendenceBasis_superset hind
  have hmem (n : ℕ) : x + n ∈ S := by
    obtain ⟨f, hf⟩ := alg_closed_shift_automorphism hB n
    simpa [hf x (hxB rfl)] using h_patch f x hx
  exact Set.infinite_of_injective_forall_mem (fun m n h ↦ by simpa using h) hmem hS

end Stable

section interval_difference_bound

variable {R : Type} [CommRing R] {V : WeierstrassCurve R}

private noncomputable def affine_point_to_element : V.toAffine.Point → R
  | 0 => 0
  | .some x _ _ => x

private noncomputable def point_y_coord : V.toAffine.Point → R
  | 0 => 0
  | .some _ y _ => y

end interval_difference_bound

private theorem torsion_points_are_algebraic_over_base {F : Type} [Field F] [Algebra F ℂ]
    (W : WeierstrassCurve F) {n : ℕ}
    (hT : {P : (W.baseChange ℂ).toAffine.Point | n • P = 0}.Finite) {x y : ℂ}
    (h : (W.baseChange ℂ).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h : (W.baseChange ℂ).toAffine.Point) = 0) :
    IsAlgebraic F x ∧ IsAlgebraic F y := by
  set T := {P : (W.baseChange ℂ).toAffine.Point | n • P = 0}
  have hS : (affine_point_to_element '' T ∪ point_y_coord '' T).Finite := (hT.image _).union (hT.image _)
  have h_patch : ∀ f : ℂ →ₐ[F] ℂ, ∀ z ∈ affine_point_to_element '' T ∪ point_y_coord '' T,
      f z ∈ affine_point_to_element '' T ∪ point_y_coord '' T := by
    intro f z hz
    have is_unit_preserved_under_ring_map (P : (W.baseChange ℂ).toAffine.Point) (hP : P ∈ T) :
        Point.map (W' := W) f P ∈ T := by
      change n • Point.map (W' := W) f P = 0
      rw [← map_nsmul, show n • P = 0 from hP, map_zero]
    rcases hz with ⟨P, wronskian_vanishing_membership, rfl⟩ | ⟨P, wronskian_vanishing_membership, rfl⟩
    · refine Or.inl ⟨_, is_unit_preserved_under_ring_map P wronskian_vanishing_membership, ?_⟩
      cases P with
      | zero => exact (map_zero f).symm
      | some => rfl
    · refine Or.inr ⟨_, is_unit_preserved_under_ring_map P wronskian_vanishing_membership, ?_⟩
      cases P with
      | zero => exact (map_zero f).symm
      | some => rfl
  have wronskian_vanishing_membership : (Point.some x y h : (W.baseChange ℂ).toAffine.Point) ∈ T := hP
  exact ⟨finite_invariant_set_algebraic hS h_patch (Or.inl ⟨_, wronskian_vanishing_membership, rfl⟩),
    finite_invariant_set_algebraic hS h_patch (Or.inr ⟨_, wronskian_vanishing_membership, rfl⟩)⟩

theorem torsion_points_are_algebraic_over_Q (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {n : ℕ}
    (hn : 0 < n) {x y : ℂ} (h : (W.map σ).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h : (W.map σ).toAffine.Point) = 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  let _ : Algebra F ℂ := σ.toAlgebra
  obtain ⟨L, hL⟩ := hU (W.map σ) (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero σ).2 hΔ)
  have hT := torsion_points_finite hF hL hn
  obtain ⟨hx, hy⟩ := torsion_points_are_algebraic_over_base (F := F) W hT h hP
  exact ⟨hx.restrictScalars ℚ, hy.restrictScalars ℚ⟩

end valuation_height_bounds_4
