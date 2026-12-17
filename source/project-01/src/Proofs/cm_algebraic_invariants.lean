import Mathlib
import Proofs.galois_elliptic_invariants
import Proofs.elliptic_curve_j_invariant
import Proofs.elliptic_curve_tangent_ratio
import Proofs.weierstrass_p_sigma_lattice
import Proofs.elliptic_torsion_bound_2
import Proofs.namespace_membership

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.formally_etale_derivation_extension

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem map_lattice_compat (integral_operator_analytic : algebraicClosure ℚ ℂ) :
    (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      elliptic_torsion_conjecture.augmented_label (algebraMap (algebraicClosure ℚ ℂ) ℂ integral_operator_analytic) := by
  ext <;> simp [elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]

theorem cm_invariants_algebraic_result : abc_analytic_foundation.G.cm_invariants_algebraic := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨integral_operator_analytic, rfl⟩ : ∃ integral_operator_analytic : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ integral_operator_analytic = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with h_renamed_2
  obtain ⟨m, hm_bound, h_trivial_namespace⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership (algebraicClosure ℚ ℂ) ℂ ι integral_operator_analytic
  have hfin := finite_additive_order_from_lattice (ι integral_operator_analytic) L hc w N hN hw
  have valuation_subring_integral : ∃ spec_condition_a : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Point, m spec_condition_a = period_pair_point L (ι integral_operator_analytic) w := by
    cases hT : period_pair_point L (ι integral_operator_analytic) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have add_order_eq_n_2 : addOrderOf (Point.some x y h : (elliptic_torsion_conjecture.augmented_label (ι integral_operator_analytic)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.sub_result_instance (ι integral_operator_analytic) hl x y h add_order_eq_n_2
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨residual_vector, rfl⟩ : ∃ residual_vector : algebraicClosure ℚ ℂ, ι residual_vector = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Nonsingular x0 residual_vector := by
        refine (WeierstrassCurve.Affine.map_nonsingular (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine ι.injective x0 residual_vector).1 ?_
        convert h using 2
        exact map_lattice_compat integral_operator_analytic
      obtain ⟨h', e⟩ := h_trivial_namespace x0 residual_vector h0
      exact ⟨_, e⟩
  obtain ⟨spec_condition_a, valuation_subring_integral⟩ := valuation_subring_integral
  have h_span_finite : IsOfFinAddOrder spec_condition_a := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m hm_bound, valuation_subring_integral, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples spec_condition_a) := h_span_finite.finite_zmultiples
  have ratio_le_sum_cross := (elliptic_torsion_conjecture.F.ring_hom_preserves_extended_invariants_restated (algebraicClosure ℚ ℂ) ℂ ι integral_operator_analytic m h_trivial_namespace
    (AddSubgroup.zmultiples spec_condition_a)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, valuation_subring_integral] at ratio_le_sum_cross
  have existence_n_tau : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := elliptic_torsion_conjecture.weierstrass_period_bounds.utility_lemma_2 (ι integral_operator_analytic) L L' hc existence_n_tau
  rw [kernel_is_zmultiples (ι integral_operator_analytic) L L' hc w hL'] at h1
  have shifted_poly_eq : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L' (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (ι integral_operator_analytic)) = (elliptic_torsion_conjecture.g integral_operator_analytic (AddSubgroup.zmultiples spec_condition_a)).map ι := by
    rw [h1]
    convert ratio_le_sum_cross using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) shifted_poly_eq
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) shifted_poly_eq
  simp only [coeff_map, (coefficients_of_transformed_polynomial L' _).1, (coefficients_of_transformed_polynomial L' _).2] at c1 c0
  have ha : elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (ι integral_operator_analytic) = ι (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one integral_operator_analytic) := by simp [elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
  rw [ha] at c1 c0
  set field_extension_valuation_closure := (elliptic_torsion_conjecture.g integral_operator_analytic (AddSubgroup.zmultiples spec_condition_a)).coeff 1
  set q0 := (elliptic_torsion_conjecture.g integral_operator_analytic (AddSubgroup.zmultiples spec_condition_a)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one integral_operator_analytic ^ 2 / 3 - field_extension_valuation_closure)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one integral_operator_analytic ^ 3 / 27 - 4 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one integral_operator_analytic ^ 2 / 3 - field_extension_valuation_closure) * elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one integral_operator_analytic / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one integral_operator_analytic) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [h_renamed_2, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end abc_analytic_foundation.G.formally_etale_derivation_extension

namespace abc_analytic_foundation.G

theorem diagonalization_step_result : cm_invariants_algebraic := formally_etale_derivation_extension.cm_invariants_algebraic_result

theorem special_submonoid_holds : ideal_dimension_formula := ⟨divisor_count_is_subpolynomial, bounded_separating_polynomial_bound, diagonalization_step_result⟩

end abc_analytic_foundation.G
