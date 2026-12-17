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

theorem map_lattice_compat (p_adic_prime_nonzero : algebraicClosure ℚ ℂ) :
    (elliptic_torsion_conjecture.augmented_label p_adic_prime_nonzero).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      elliptic_torsion_conjecture.augmented_label (algebraMap (algebraicClosure ℚ ℂ) ℂ p_adic_prime_nonzero) := by
  ext <;> simp [elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]

theorem cm_invariants_algebraic_result : abc_analytic_foundation.G.cm_invariants_algebraic := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨p_adic_prime_nonzero, rfl⟩ : ∃ p_adic_prime_nonzero : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ p_adic_prime_nonzero = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with h_renamed_2
  obtain ⟨m, hm_bound, h_trivial_namespace⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership (algebraicClosure ℚ ℂ) ℂ ι p_adic_prime_nonzero
  have hfin := finite_additive_order_from_lattice (ι p_adic_prime_nonzero) L hc w N hN hw
  have valuation_subring_integral : ∃ spec_condition_a : (elliptic_torsion_conjecture.augmented_label p_adic_prime_nonzero).toAffine.Point, m spec_condition_a = period_pair_point L (ι p_adic_prime_nonzero) w := by
    cases hT : period_pair_point L (ι p_adic_prime_nonzero) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have add_order_eq_n_2 : addOrderOf (Point.some x y h : (elliptic_torsion_conjecture.augmented_label (ι p_adic_prime_nonzero)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.sub_result_instance (ι p_adic_prime_nonzero) hl x y h add_order_eq_n_2
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨y0_in_domain_X, rfl⟩ : ∃ y0_in_domain_X : algebraicClosure ℚ ℂ, ι y0_in_domain_X = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (elliptic_torsion_conjecture.augmented_label p_adic_prime_nonzero).toAffine.Nonsingular x0 y0_in_domain_X := by
        refine (WeierstrassCurve.Affine.map_nonsingular (elliptic_torsion_conjecture.augmented_label p_adic_prime_nonzero).toAffine ι.injective x0 y0_in_domain_X).1 ?_
        convert h using 2
        exact map_lattice_compat p_adic_prime_nonzero
      obtain ⟨h', e⟩ := h_trivial_namespace x0 y0_in_domain_X h0
      exact ⟨_, e⟩
  obtain ⟨spec_condition_a, valuation_subring_integral⟩ := valuation_subring_integral
  have h_span_finite : IsOfFinAddOrder spec_condition_a := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m hm_bound, valuation_subring_integral, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples spec_condition_a) := h_span_finite.finite_zmultiples
  have boolean_component_weight := (elliptic_torsion_conjecture.F.ring_hom_preserves_extended_invariants_restated (algebraicClosure ℚ ℂ) ℂ ι p_adic_prime_nonzero m h_trivial_namespace
    (AddSubgroup.zmultiples spec_condition_a)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, valuation_subring_integral] at boolean_component_weight
  have existence_n_tau : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := elliptic_torsion_conjecture.weierstrass_period_bounds.utility_lemma_2 (ι p_adic_prime_nonzero) L L' hc existence_n_tau
  rw [kernel_is_zmultiples (ι p_adic_prime_nonzero) L L' hc w hL'] at h1
  have shifted_poly_eq : elliptic_torsion_conjecture.weierstrass_period_bounds.trace_nilpotency_bound L' (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (ι p_adic_prime_nonzero)) = (elliptic_torsion_conjecture.g p_adic_prime_nonzero (AddSubgroup.zmultiples spec_condition_a)).map ι := by
    rw [h1]
    convert boolean_component_weight using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) shifted_poly_eq
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) shifted_poly_eq
  simp only [coeff_map, (coefficients_of_transformed_polynomial L' _).1, (coefficients_of_transformed_polynomial L' _).2] at c1 c0
  have ha : elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (ι p_adic_prime_nonzero) = ι (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one p_adic_prime_nonzero) := by simp [elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
  rw [ha] at c1 c0
  set q_bracket_bound := (elliptic_torsion_conjecture.g p_adic_prime_nonzero (AddSubgroup.zmultiples spec_condition_a)).coeff 1
  set q0 := (elliptic_torsion_conjecture.g p_adic_prime_nonzero (AddSubgroup.zmultiples spec_condition_a)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one p_adic_prime_nonzero ^ 2 / 3 - q_bracket_bound)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one p_adic_prime_nonzero ^ 3 / 27 - 4 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one p_adic_prime_nonzero ^ 2 / 3 - q_bracket_bound) * elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one p_adic_prime_nonzero / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one p_adic_prime_nonzero) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [h_renamed_2, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end abc_analytic_foundation.G.formally_etale_derivation_extension

namespace abc_analytic_foundation.G

theorem diagonalization_step_result : cm_invariants_algebraic := formally_etale_derivation_extension.cm_invariants_algebraic_result

theorem special_submonoid_result : h_main_conjunction := ⟨divisor_count_is_subpolynomial, bounded_separating_polynomial_bound, diagonalization_step_result⟩

end abc_analytic_foundation.G
