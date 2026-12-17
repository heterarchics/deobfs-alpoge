import Proofs.max_modulus_sum
import Proofs.embedding_coefficient_bounds
import Proofs.bounding_function_properties
import Proofs.infinite_place_bound

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem closure_under_operations_exponential_and_computability_lemmas {A : ℕ → ℕ → ℕ → ℕ → ℕ} {binary_fn : ℕ → ℕ → ℕ}
    {B : ℕ → ℕ → ℕ} (hA : infinite_place_bound_uniform A) (hC : uniform_discriminant_bound_height_and_lattice_definitions_3 binary_fn)
    (h_approx_degree_bound : complex_approximation_degree_and_conjugate_bound) (h_implication_valuation : number_field_approximation_with_height_bound_exponential_and_computability_lemmas B) :
    positive_diagonal_quadratic_form fun k H => total_degree_bound_exponential_and_computability_lemmas A binary_fn k (B k H) := by
  intro k H a u hu r hr s β Q group_convolution_form hs m hm
  obtain ⟨K, residue_field_alg_inst, iN, σ, τ, h_log_le_linear, hστ, aeval_gen_zero⟩ := h_implication_valuation k H a u hu
  obtain ⟨s', α, P, D, hD0, -, card_le_g_pow, theta_in_nonunits, h_submodule_eq_pull⟩ := aeval_gen_zero r hr
  obtain ⟨h_factorization_10, hnr, hconj⟩ := h_approx_degree_bound k H a u hu r hr s' _ _ h_submodule_eq_pull
  rw [max_modulus_sum_independent_of_representation group_convolution_form h_submodule_eq_pull]
  have unitary_from_special : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hs' : 0 < s' := by
    obtain ⟨j, -⟩ := uniqueness_of_representation nonvanishing_determinant_from_weighted_sum group_convolution_form h_submodule_eq_pull ⟨0, hs⟩
    exact Fin.pos j
  have fold_norm_bound : ∀ i, (C (σ D)⁻¹ * (P i).map σ).natDegree = (P i).natDegree := fun i => by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero unitary_from_special), Polynomial.natDegree_map]
  have deg_sum_le : ∑ i, ((P i).natDegree + 1) ≤ k := by simpa only [fold_norm_bound] using h_factorization_10
  have total_coeff_degree : ∀ i, (P i).natDegree ≤ k := fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hnk : s' ≤ k := by
    have h1 : ∑ _i : Fin s', (1 : ℕ) ≤ ∑ i, ((P i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hP0 : ∀ i, P i ≠ 0 := fun i h => h_submodule_eq_pull.2.2.1 i (by simp [h])
  have hα : multiplicative_independence_height_and_lattice_definitions α := by
    refine ⟨fun i h => h_submodule_eq_pull.2.1 i (by simp [h]), fun i j hij p hp h1 => hnr.2 i j hij p hp ?_⟩
    have := congrArg σ h1
    rw [map_pow, map_div₀, map_one] at this
    exact this
  have bounded_integral_element : ∀ i, bounded_integral_element_height_and_lattice_definitions ((B k H : ℝ) + 1) (α i) := fun i =>
    ⟨(card_le_g_pow i).1, fun φ => ((card_le_g_pow i).2 φ).trans (by linarith)⟩
  have h_not_in_b : ∀ i j, bounded_integral_element_height_and_lattice_definitions ((B k H : ℝ) + 1) ((P i).coeff j) := fun i j =>
    ⟨(theta_in_nonunits i j).1, fun φ => ((theta_in_nonunits i j).2 φ).trans (by linarith)⟩
  have h_eventually_bound : ∀ i, ‖σ (α i)‖ ≤ max_abs_char_root fun i => σ (α i) := fun i => by
    unfold max_abs_char_root
    have := Finset.le_sup (f := fun i => ‖σ (α i)‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hs'⟩, Finset.mem_univ _⟩
    fun i => ‖σ (α i)‖₊
  have hR : ∃ i, ‖σ (α i)‖ = max_abs_char_root fun i => σ (α i) :=
    ⟨i₀, by unfold max_abs_char_root; rw [hi₀]; rfl⟩
  set T := ∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = max_abs_char_root fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT
  set T' := ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = max_abs_char_root fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT'
  have hlt : ‖T'‖ < ‖T‖ :=
    sprung_dominant_term_inequality hA hC σ τ hστ α P hnk h_log_le_linear hα hP0 total_coeff_degree bounded_integral_element h_not_in_b hR h_eventually_bound m hm
  have exp_nilpotent_intertiner : (u (double_factorial_bound_height_and_lattice_definitions k * m + r) : ℂ) =
      (σ D)⁻¹ * ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m := by
    rw [h_submodule_eq_pull.2.2.2 m, weighted_polynomial_eval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast]
    ring
  have hsplit : ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m = T + T' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS : ∑ i ∈ dominant_roots_indices (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m = (σ D)⁻¹ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_natCast, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    ring
  have finrank_eq_3 : (∑ i ∈ dominant_roots_indices (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m).im = 0 :=
    conjugate_symmetric_sum_imag_zero h_submodule_eq_pull.1 hconj (m : ℝ) m
  rw [hS] at finrank_eq_3
  have hV : dominant_term_real_part (fun i => σ (α i)) (fun i => C (σ D)⁻¹ * (P i).map σ) m m =
      ((σ D)⁻¹ * T).re := by
    unfold dominant_term_real_part
    rw [hS]
  have hu' : (u (double_factorial_bound_height_and_lattice_definitions k * m + r) : ℝ) = ((σ D)⁻¹ * T).re + ((σ D)⁻¹ * T').re := by
    have h := congrArg Complex.re exp_nilpotent_intertiner
    rw [hsplit, mul_add, Complex.add_re, Complex.intCast_re] at h
    exact h
  rw [hV, hu']
  have hc : 0 < ‖(σ D)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero unitary_from_special)
  have hw : |((σ D)⁻¹ * T').re| < |((σ D)⁻¹ * T).re| := by
    have h1 : |((σ D)⁻¹ * T').re| ≤ ‖(σ D)⁻¹ * T'‖ := Complex.abs_re_le_norm _
    have h2 : ‖(σ D)⁻¹ * T‖ = |((σ D)⁻¹ * T).re| := by
      conv_lhs => rw [show (σ D)⁻¹ * T = ((((σ D)⁻¹ * T).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [finrank_eq_3])]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul] at h1 h2
    calc _ ≤ ‖(σ D)⁻¹‖ * ‖T'‖ := h1
      _ < ‖(σ D)⁻¹‖ * ‖T‖ := mul_lt_mul_of_pos_left hlt hc
      _ = _ := h2
  rcases lt_trichotomy ((σ D)⁻¹ * T).re 0 with h | h | h
  · rw [abs_of_neg h] at hw
    have := (abs_lt.mp hw).2
    exact mul_pos_of_neg_of_neg (by linarith) h
  · rw [h, abs_zero] at hw
    exact absurd hw (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at hw
    have := (abs_lt.mp hw).1
    exact mul_pos (by linarith) h

theorem main_theorem_9 (h_approx_degree_bound : complex_approximation_degree_and_conjugate_bound)
    (h_implication_valuation : exists_computable_height_bound_function_exponential_and_computability_lemmas_2) : exists_computable_positive_bound := by
  obtain ⟨A, h_chart_def, hA⟩ := infinite_place_bound_computability
  obtain ⟨binary_fn, h_divisibility_3, hC⟩ := computable_discriminant_bound_property
  obtain ⟨B, hBc, hB⟩ := h_implication_valuation
  exact ⟨fun k H =>
      total_degree_bound_exponential_and_computability_lemmas (fun n e d t => A (n, e, d, t)) (fun N d => binary_fn (N, d)) k (B k H),
    computable_iterated_recursion_exponential_and_computability_lemmas h_chart_def h_divisibility_3 hBc, closure_under_operations_exponential_and_computability_lemmas hA hC h_approx_degree_bound hB⟩

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
