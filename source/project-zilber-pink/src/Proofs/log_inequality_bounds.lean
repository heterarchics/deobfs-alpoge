module

public import Proofs.logarithmic_lower_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem nat_le_cube (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k)
    nlinarith

theorem log_two_hr_nonneg (a b : ℕ) : 0 ≤ Real.log (2 * ((a : ℝ) * b)) := by
  have h : (2 * ((a : ℝ) * b)) = ((2 * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_two_Hab_nonneg (H a b : ℕ) : 0 ≤ Real.log (2 * (H : ℝ) * ((a : ℝ) * b)) := by
  have h : (2 * (H : ℝ) * ((a : ℝ) * b)) = ((2 * H * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem property_d_for_large_C {C : ℝ} (hC : 920 ≤ C) : d.elliptic_height_decomposition C := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, h_witness_3_3⟩ := coprime_prime_decomposition_bound E hc hp
  have hdisj : ∀ v, Disjoint (𝔓 v) ν.supp := fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((h_witness_3_3 v).1 ℓ h1)
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := log_two_n_nonneg_bilinear_height_log_bound E.H
  have total_rank_sum_eq : E.is_real_vector = k * R := uniform_R_equals_k_times_R E hR
  have h_matrix_eq : (E.is_real_vector : ℝ) = k * R := by exact_mod_cast total_rank_sum_eq
  have hpe := d_property_for_large_C_bilinear_height_log_bound_4 d (le_refl 200) E p ν 𝔓 hc hp hd hdisj
  have hg := entropy_energy_bound d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hfc : p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of ≤ E.is_real_vector := euclidean_step_telescoping_bounds.le_R (euclidean_step_telescoping_bounds.bound_at_infinity E hp)
  have coeff_complex_height_bound : ∀ v, p_adic_norm_formula (E.z v).is_rat_of ≤ R := fun v => by
    have := euclidean_step_telescoping_bounds.le_R (E.int v); rwa [hR v] at this
  have hnn : ∀ v, p_adic_norm_formula (E.z v).is_rat_of * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of ≤ R * (k * R) := fun v => by
    rw [← h_matrix_eq]; exact mul_le_mul (coeff_complex_height_bound v) hfc dist_nonneg (Nat.cast_nonneg _)
  have cl_plus_aj_bound : ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) ≤
      ∑ v, A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    have : ∀ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) ≤
        A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) + k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R)) := by
      intro v
      have h1 := (h_witness_3_3 v).2.2 (E.box_sum_over_finite_set (imag_det_def p)) (E.z v)
      have h3 : 0 ≤ (k : ℝ) * (2 * Real.log (2 * (E.H : ℝ))) := by positivity
      have := mul_le_mul_of_nonneg_left (hnn v) h3
      linarith
    calc _ ≤ ∑ v, (A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => this v
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := main_complex_inequality_2 hC k R E.H (fun h => by rw [← total_rank_sum_eq] at h; exact matrix_submodule_construction.H_at_least_one E h)
  have analytic_approx_3 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_two_hr_nonneg k R)
  have iterated_tower_bounds_3 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_two_Hab_nonneg E.H k R)
  rw [h_matrix_eq] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := weighted_variance_inequality E hp hR (ht p) (ln := fun v => weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by
        have h1 := (h_witness_3_3 v).2.1
        have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_matrix_eq] at mid
    linarith [hpe.1]
  · have hu := euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v
    have h1 := matroid_structure_entropy_decomposition_determinant_3.global_pairing_log_bound hu (E.box_sum_over_finite_set (imag_det_def p)) (E.z v)
    have h2 := log_u_bound E hc hp v
    have quadratic_form_real_part_nonnegativity : 0 ≤ p_adic_norm_formula (E.z v).is_rat_of * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 quadratic_form_real_part_nonnegativity
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have reduction_coordinate_height_dichotomy : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (nat_le_cube k) (by positivity)
    have h7 := le_abs_self (A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v))
    have implies_chain_step : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [bounded_matrix_family.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v₀
    have hp2 : p.2 ≠ 0 := by
      intro h; rw [h] at hlt; simp at hlt
    have h_approx_bound_22 : ht p = Real.log |(p.2 : ℝ)| := euclidean_step_telescoping_bounds.ht_eq_log_abs_when_first_smaller hlt
    have l_x_prime_eq : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by exact_mod_cast hp2)) (abs_ne_zero.mpr (by exact_mod_cast hp1))]
    have mid := weighted_variance_inequality E hp hR (ht  p)
      (ln := fun v => weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by split_ifs <;> simp) (by positivity))
      (fun v => by
        have h1 := (h_witness_3_3 v).2.1
        by_cases boolean_component_weight : v = v₀
        · subst boolean_component_weight
          simp only [ne_eq, eq_self_iff_true, not_true_eq_false, ite_true, ite_false]
          have h_coeff_eq_15 : Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| := by rw [hu0]
          linarith
        · have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
          simp only [ne_eq, boolean_component_weight, not_false_eq_true, if_true, if_false]
          linarith)
    beta_reduce at mid
    have hsum : ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) *
        (weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0) =
        ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) * weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) +
          ((E.R v₀ : ℝ) - (E.z v₀).step_mean) * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      h_matrix_eq] at mid
    have h_pe_apply := hpe.2 v₀ hv₀ hlt
    have hb : d.cross_entropy_sum (E.box_sum_over_finite_set (imag_det_def p)) (E.z v₀) E.is_real_vector (E.R v₀) (p.2 / p.1) =
        d.cross_entropy_sum (E.box_sum_over_finite_set (imag_det_def p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [total_rank_sum_eq, hR v₀]
    rw [hb] at h_pe_apply
    rw [Finset.sum_filter]
    linarith

end additive_combinatorics_sieve.entropy_admissibility
