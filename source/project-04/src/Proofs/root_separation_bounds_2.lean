import Proofs.viscosity_solution_equiv
import Proofs.mv_poly_growth_and_diff
import Proofs.monic_polynomial_root_bounds

noncomputable section

open Polynomial

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.implicit_function_roots_2.mapped_polynomial_roots

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.implicit_function_roots_2.root_separation_monic
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.liouville_polynomial_growth.mv_polynomial_growth_differentiability

variable {n : ℕ} (Z : implicit_function_data_main_multivariable_approximation n)

private theorem eval_eqn_at_point (ξ : complex_vector_main_multivariable_approximation n) (t : ℂ) :
    ring_hom_from_pq Z.eqn (ξ, t) = (Z.eqn.map (MvPolynomial.eval ξ)).eval t :=
  (eval_map _ _).symm

private theorem mapped_polynomial_is_monic (ξ : complex_vector_main_multivariable_approximation n) : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _

private theorem mapped_polynomial_degree_preserved (ξ : complex_vector_main_multivariable_approximation n) :
    (Z.eqn.map (MvPolynomial.eval ξ)).natDegree = Z.eqn.natDegree := Z.monic.natDegree_map _

private theorem root_characterization (ξ : complex_vector_main_multivariable_approximation n) (t : ℂ) :
    t ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots ↔ ring_hom_from_pq Z.eqn (ξ, t) = 0 := by
  rw [mem_roots (mapped_polynomial_is_monic Z ξ).ne_zero, IsRoot.def, eval_eqn_at_point]

theorem root_norm_bound_mapped_polynomial_roots : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : complex_vector_main_multivariable_approximation n) (t : ℂ),
    ring_hom_from_pq Z.eqn (ξ, t) = 0 → ‖t‖ ≤ K * (1 + ‖ξ‖) ^ L := by
  choose c m hc hm using fun i => mv_poly_polynomial_growth (Z.eqn.coeff i)
  have hc0 : 0 ≤ ∑ k ∈ Finset.range Z.eqn.natDegree, c k := Finset.sum_nonneg fun k _ => hc k
  refine ⟨1 + ∑ k ∈ Finset.range Z.eqn.natDegree, c k, ∑ k ∈ Finset.range Z.eqn.natDegree, m k,
    by linarith, fun ξ t ht => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := root_magnitude_bound_monic_polynomial_root_bounds (mapped_polynomial_is_monic Z ξ) ((root_characterization Z ξ t).2 ht |> fun h =>
    (mem_roots (mapped_polynomial_is_monic Z ξ).ne_zero).1 h)
  rw [mapped_polynomial_degree_preserved Z ξ] at h1
  have one_le_dim : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := one_le_pow₀ hX
  have hsum : ∑ k ∈ Finset.range Z.eqn.natDegree, ‖(Z.eqn.map (MvPolynomial.eval ξ)).coeff k‖ ≤
      (∑ k ∈ Finset.range Z.eqn.natDegree, c k) *
        (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [coeff_map]
    exact (hm k ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX
      (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hk)) (hc k))
  rw [add_mul, one_mul]
  linarith

theorem root_separation_bound_mapped_polynomial_roots : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : complex_vector_main_multivariable_approximation n) (t t' : ℂ),
    MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 → ring_hom_from_pq Z.eqn (ξ, t) = 0 → ring_hom_from_pq Z.eqn (ξ, t') = 0 → t ≠ t' →
      ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖ := by
  obtain ⟨bounded_kernel_set, Lr, hKr, bounded_integral_power_and_root⟩ := root_norm_bound_mapped_polynomial_roots Z
  obtain ⟨a, b, hab⟩ := Z.bezout_identity_for_norm_derivative
  obtain ⟨Cb, index_degree, hb⟩ := poly_of_mv_poly_growth b
  refine ⟨(|Cb| + 1) * (1 + bounded_kernel_set) ^ index_degree * (2 * bounded_kernel_set) ^ (Z.eqn.natDegree - 2),
    index_degree + Lr * index_degree + Lr * (Z.eqn.natDegree - 2), by positivity, fun ξ t t' _ ht ht' kernel_nonzero => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have deriv_integrable_2 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ bounded_kernel_set * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => bounded_integral_power_and_root ξ u ((root_characterization Z ξ u).1 hu)
  have homogeneous_poly_deriv_at_zero := monic_derivative_bound_at_root (mapped_polynomial_is_monic Z ξ) hR ((root_characterization Z ξ t).2 ht)
    ((root_characterization Z ξ t').2 ht') kernel_nonzero
  rw [mapped_polynomial_degree_preserved Z ξ] at homogeneous_poly_deriv_at_zero
  have h_bezout : (b.map (MvPolynomial.eval ξ)).eval t *
      (Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t = MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds := by
    have h := congrArg (fun P => (P.map (MvPolynomial.eval ξ)).eval t) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, ← derivative_map] at h
    have hq : (Z.eqn.map (MvPolynomial.eval ξ)).eval t = 0 := by rw [← eval_eqn_at_point]; exact ht
    rw [hq, mul_zero, zero_add] at h
    exact h
  have h1t : 1 + ‖t‖ ≤ (1 + bounded_kernel_set) * (1 + ‖ξ‖) ^ Lr := by
    have := bounded_integral_power_and_root ξ t ht
    rw [add_mul, one_mul]
    linarith
  have hbt : ‖(b.map (MvPolynomial.eval ξ)).eval t‖ ≤
      |Cb| * (1 + ‖ξ‖) ^ index_degree * ((1 + bounded_kernel_set) * (1 + ‖ξ‖) ^ Lr) ^ index_degree := by
    rw [eval_map]
    refine (hb ξ t).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (pow_le_pow_left₀ (by positivity) h1t index_degree) (by positivity) (by positivity))
  calc ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖
      = ‖(b.map (MvPolynomial.eval ξ)).eval t‖ *
          ‖(Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t‖ := by rw [← h_bezout, norm_mul]
    _ ≤ (|Cb| * (1 + ‖ξ‖) ^ index_degree * ((1 + bounded_kernel_set) * (1 + ‖ξ‖) ^ Lr) ^ index_degree) *
          (‖t - t'‖ * (2 * (bounded_kernel_set * (1 + ‖ξ‖) ^ Lr)) ^ (Z.eqn.natDegree - 2)) :=
        mul_le_mul hbt homogeneous_poly_deriv_at_zero (norm_nonneg _) (by positivity)
    _ = |Cb| * (1 + bounded_kernel_set) ^ index_degree * (2 * bounded_kernel_set) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (index_degree + Lr * index_degree + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        simp only [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (|Cb| + 1) * (1 + bounded_kernel_set) ^ index_degree * (2 * bounded_kernel_set) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (index_degree + Lr * index_degree + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        gcongr
        linarith

theorem root_separation_lipschitz_bound : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : complex_vector_main_multivariable_approximation n) (t s : ℂ),
    ring_hom_from_pq Z.eqn (ξ, t) = 0 → ‖s - t‖ ≤ 1 → ‖ring_hom_from_pq Z.eqn (ξ, s)‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖s - t‖ := by
  obtain ⟨bounded_kernel_set, Lr, hKr, bounded_integral_power_and_root⟩ := root_norm_bound_mapped_polynomial_roots Z
  refine ⟨(2 * bounded_kernel_set + 1) ^ (Z.eqn.natDegree - 1), Lr * (Z.eqn.natDegree - 1), by positivity,
    fun ξ t s ht hst => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have deriv_integrable_2 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ bounded_kernel_set * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => bounded_integral_power_and_root ξ u ((root_characterization Z ξ u).1 hu)
  have h := monic_eval_bound_via_root (mapped_polynomial_is_monic Z ξ) hR ((root_characterization Z ξ t).2 ht) s
  rw [mapped_polynomial_degree_preserved Z ξ, ← eval_eqn_at_point] at h
  have hs : ‖s‖ + bounded_kernel_set * (1 + ‖ξ‖) ^ Lr ≤ (2 * bounded_kernel_set + 1) * (1 + ‖ξ‖) ^ Lr := by
    have h1 := norm_sub_norm_le s t
    have h2 := bounded_integral_power_and_root ξ t ht
    nlinarith
  calc ‖ring_hom_from_pq Z.eqn (ξ, s)‖ ≤ ‖s - t‖ * (‖s‖ + bounded_kernel_set * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := h
    _ ≤ ‖s - t‖ * ((2 * bounded_kernel_set + 1) * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := by gcongr
    _ = (2 * bounded_kernel_set + 1) ^ (Z.eqn.natDegree - 1) * (1 + ‖ξ‖) ^ (Lr * (Z.eqn.natDegree - 1)) *
          ‖s - t‖ := by
        simp only [mul_pow, ← pow_mul]; ring

theorem root_existence_near_approximate (ξ : complex_vector_main_multivariable_approximation n) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ‖ring_hom_from_pq Z.eqn (ξ, s)‖ < ρ ^ Z.eqn.natDegree) :
    ∃ t, ring_hom_from_pq Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < ρ := by
  rw [eval_eqn_at_point, ← mapped_polynomial_degree_preserved Z ξ] at hs
  obtain ⟨t, ht, hst⟩ := small_eval_implies_close_to_root (mapped_polynomial_is_monic Z ξ) hρ hs
  exact ⟨t, (root_characterization Z ξ t).1 ht, hst⟩

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.implicit_function_roots_2.mapped_polynomial_roots
