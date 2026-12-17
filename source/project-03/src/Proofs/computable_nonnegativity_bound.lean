import Proofs.computability_factorial_bounds
import Proofs.multivariable_exponential_identities
import Proofs.exponential_sum_diophantine
import Proofs.computability_closure
import Proofs.poly_recurrence_number_field
import Proofs.lagrange_basis_uniqueness
import Proofs.recurrence_approximation
import Proofs.weighted_sum_nonvanishing

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem of_B_N (h_ae_linear : nonvanishing_determinant_condition) (h_roth_theorem : complex_approximation_degree_and_conjugate_bound)
    {B N : ℕ → ℕ → ℕ} (hF : number_field_approximation_with_height_bound_exponential_and_computability_lemmas B) (hS : positive_diagonal_quadratic_form N) :
    eventual_nonnegativity (max_bound_N_and_bounding B N) := by
  intro k H a u hu r hr s β Q group_convolution_form hstab m hm
  classical
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have h1 := group_convolution_form.2.2.2 m
    rw [weighted_polynomial_eval_sum, Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h2 : u (double_factorial_bound_height_and_lattice_definitions k * m + r) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨K, _, _, σ, τ, total_coeff_degree, hτ, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hF k H a u hu
  obtain ⟨t, preimage_elem, quadratic_form_axioms, separating_polynomial, hD0, h_param_power_bound, h_bounded_height_5, hQb, h_kahler_gen⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat r hr
  obtain ⟨h_factorization_10, -, -⟩ := h_roth_theorem k H a u hu r hr s β Q group_convolution_form
  have h_indexed_bound : ∀ i, ∃ j, σ (preimage_elem j) = β i ∧ C (σ separating_polynomial)⁻¹ * (quadratic_form_axioms j).map σ = Q i := fun i =>
    exponential_sum_injectivity h_ae_linear group_convolution_form.1 group_convolution_form.2.1 group_convolution_form.2.2.1 h_kahler_gen.1 h_kahler_gen.2.1
      (fun m => (group_convolution_form.2.2.2 m).symm.trans (h_kahler_gen.2.2.2 m)) i
  choose f w_choice lin_indep using h_indexed_bound
  have h_approx_bound_11 : ∀ x : K, bounded_integral_element_height_and_lattice_definitions (B k H) x → log_height_single_element x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : bounded_integral_element_height_and_lattice_definitions ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := log_bound_on_algebraic_elements_main K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : log_height_single_element x = height_with_unity_prepended ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, log_height_single_element (x * y) ≤ log_height_single_element x + log_height_single_element y :=
    fun x y => (height_subadditivity_from_normalization height_normalization_conjecture_theorem K x y).1
  have hinv : ∀ x : K, log_height_single_element x⁻¹ = log_height_single_element x := fun x => by
    simpa using height_power_multiplicativity_from_normalization height_normalization_conjecture_theorem K x (-1)
  have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
  obtain ⟨h_exists_map_2, h_is_integral_14⟩ : ∃ h_exists_map_2 : Fin s → K, h_exists_map_2 = fun i => preimage_elem (f i) := ⟨_, rfl⟩
  obtain ⟨good_data, hPK⟩ : ∃ good_data : Fin s → K[X], good_data = fun i => C separating_polynomial⁻¹ * quadratic_form_axioms (f i) := ⟨_, rfl⟩
  have h_sigma_ne_zero : (fun i => σ (h_exists_map_2 i)) = β := funext fun i => by rw [h_is_integral_14]; exact w_choice i
  have h_witness_72 : (fun i => (good_data i).map σ) = Q := funext fun i => by
    rw [hPK]
    simp only
    rw [Polynomial.map_mul, map_C, map_inv₀]
    exact lin_indep i
  have hα0 : ∀ i, h_exists_map_2 i ≠ 0 := fun i h0 => group_convolution_form.2.1 i (by
    have h1 : σ (h_exists_map_2 i) = β i := congrFun h_sigma_ne_zero i
    rw [← h1, h0, map_zero])
  have log_height_bound : ∀ i, log_height_single_element (h_exists_map_2 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := h_approx_bound_11 _ (h_bounded_height_5 (f i))
    rw [h_is_integral_14]; push_cast; linarith
  have h_nonvanishing_11 : ∀ i j, log_height_single_element ((good_data i).coeff j) ≤ ((2 * B k H : ℕ) : ℝ) := fun i j => by
    rw [hPK]
    simp only
    rw [coeff_C_mul]
    have h1 := hmul separating_polynomial⁻¹ ((quadratic_form_axioms (f i)).coeff j)
    rw [hinv] at h1
    have h2 := h_approx_bound_11 _ (hQb (f i) j)
    have h3 := h_approx_bound_11 _ h_param_power_bound
    push_cast
    linarith
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have h_top_le_preimage : ∀ i, (Q i).natDegree ≤ k := fun i => by
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have h_degree_bound_16 : (Finset.univ.sup fun i => (good_data i).natDegree) ≤ k := Finset.sup_le fun i _ => by
    have h1 : (good_data i).natDegree = (Q i).natDegree := by
      rw [← congrFun h_witness_72 i, natDegree_map_eq_of_injective σ.injective]
    rw [h1]
    exact h_top_le_preimage i
  obtain ⟨L, c, E, y, l_pos, -, -, h_entry_bound_2, hch, total_degree_bound_4, finrank_eq_3, -, hpos, homogeneous_form_eval_diophantine_approximation_main_2⟩ :=
    main_polynomial_approximation_exponential_and_computability_lemmas σ τ hτ s (2 * B k H) h_exists_map_2 good_data hα0 log_height_bound h_nonvanishing_11
  rw [h_sigma_ne_zero, h_witness_72] at hpos homogeneous_form_eval_diophantine_approximation_main_2
  set d := Module.finrank ℚ K with hd
  set D₀ := factorial_power_bound_height_and_lattice_definitions_2 s (degree_bound_n_d_h s d (2 * (2 * B k H) * power_2d_d_plus_1 d)) with h_eventually_2
  set hc := 2 * (2 * B k H) + 2 * (2 * B k H) * power_2d_d_plus_1 d + 2 with term_gvmkcf
  set X₀ := threshold_bound_exponential_and_computability_lemmas d s (2 * s) D₀ k hc with h_x_nonneg
  have hg : ∀ r' ε, r' < L → ε < 2 → ∀ x : ℝ, (X₀ : ℝ) < x → ∀ z, all_unit_modulus z →
      0 ≤ (linear_combination_monomials_height_and_lattice_definitions (fun i => (c r' ε i).eval₂ σ (x : ℂ)) E z).re := by
    intro r' ε hr' hε x hx z hz
    refine real_part_nonneg_beyond_threshold D₀ (c r' ε) E h_entry_bound_2 σ (finrank_eq_3 r' ε)
      (fun x' hx' => nonvanishing_evaluation_exponential_and_computability_lemmas σ D₀ k hc (c r' ε) E h_entry_bound_2
        (fun i => (total_degree_bound_4 r' ε i).trans h_degree_bound_16) (hch r' ε hr' hε) hx') (homogeneous_form_eval_diophantine_approximation_main_2 hstab r' ε) hx hz
  have h_lt_m : (X₀ : ℝ) < m := by
    have h1 : X₀ ≤ bounding_function_k_b k (B k H) :=
      le_trans (Finset.le_sup (f := fun d => threshold_bound_exponential_and_computability_lemmas d s (2 * s)
          (factorial_power_bound_height_and_lattice_definitions_2 s (degree_bound_n_d_h s d (2 * (2 * B k H) * power_2d_d_plus_1 d))) k
          (2 * (2 * B k H) + 2 * (2 * B k H) * power_2d_d_plus_1 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le total_coeff_degree)))
        (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
          threshold_bound_exponential_and_computability_lemmas d n (2 * n)
            (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n d (2 * (2 * B k H) * power_2d_d_plus_1 d))) k
            (2 * (2 * B k H) + 2 * (2 * B k H) * power_2d_d_plus_1 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    have h2 : bounding_function_k_b k (B k H) + 1 ≤ m := (le_max_right _ _).trans hm
    exact_mod_cast (show X₀ < m by omega)
  have hV : 0 ≤ dominant_term_real_part β Q m m := by
    have h_frobenius_defect_eq : 2 * (L * (m / 2 / L) + m / 2 % L) + m % 2 = m := by
      rw [Nat.div_add_mod (m / 2) L, Nat.div_add_mod m 2]
    have h1 := hpos (m / 2 % L) (m % 2) (m / 2 / L) (m : ℝ)
      (hg _ _ (Nat.mod_lt _ l_pos) (Nat.mod_lt _ (by norm_num)) (m : ℝ) h_lt_m)
    rwa [h_frobenius_defect_eq] at h1
  have mem_adjoin_inverse_eval : N k H ≤ m := (le_max_left _ _).trans hm
  have h_diag_im_lower_bound := hS k H a u hu r hr s β Q group_convolution_form hs0 m mem_adjoin_inverse_eval
  by_contra hneg
  push_neg at hneg
  have hu0 : (u (double_factorial_bound_height_and_lattice_definitions k * m + r) : ℝ) < 0 := by exact_mod_cast hneg
  have := mul_nonpos_of_nonpos_of_nonneg hu0.le hV
  linarith

theorem computable_bound_function_existence : exists_computable_eventual_nonnegativity_bound := by
  have h_roth_theorem : complex_approximation_degree_and_conjugate_bound := main_implication_chain_instance_exponential_and_computability_lemmas nonvanishing_determinant_from_weighted_sum complex_approximation_conjugate_symmetry_main
  obtain ⟨B, hBc, hB⟩ := exists_computable_height_bound_function_exponential_and_computability_lemmas_3
  obtain ⟨N, h_n_ne_zero, hN⟩ := main_theorem_9 h_roth_theorem exists_computable_height_bound_function_exponential_and_computability_lemmas_3
  exact ⟨max_bound_N_and_bounding B N, computable_composition_bn hBc h_n_ne_zero,
    of_B_N nonvanishing_determinant_from_weighted_sum h_roth_theorem hB hN⟩

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
