import Proofs.field_jacobian_criterion

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer independent_pair_structure germ_implicit_function unit_criterion_property)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent height_bound_from_witness)
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.ideal_scaling_transfer (height_bound_coefficient_height_bounds_evaluation integrality_degree_monotone_polynomial_homogenization_lift upward_closed_field_jacobian_criterion_main_3 height_polynomial_quotient_bound)
open Fintype (card)

private theorem quadratic_plus_two_le_fourth_power {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem quadratic_le_eight_times_square (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem nat_le_exponential {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem exponential_min_lower_bound {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (h_one_le_rho : 1 ≤ P ^ E * ρ') (h_g_delta_bound : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have h_one_le_prod : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have wronskian_vanishing_membership : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (nat_le_exponential hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have h_rho_prime_pos : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have valuation_subring_integral_2 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ valuation_subring_integral_2, mul_min_of_nonneg _ _ valuation_subring_integral_2, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right wronskian_vanishing_membership h_rho_prime_pos.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left h_one_le_rho (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right wronskian_vanishing_membership hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right h_one_le_prod (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left h_g_delta_bound hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem theorem_implication_chain_holds : theorem_implication_chain_field_jacobian_criterion_main := by
  intro levels conclusion scale denominator a G G' hS polynomial_bound_implies_main merge rho_def input h_input_2 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn h_sigma_bound h_coeff_4 h_bound_57 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_delta_nonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := quadratic_plus_two_le_fourth_power (s := g + a) (by omega)
  obtain ⟨den, cof, num, h_denom, h_pres, term_bscqoh, hpres⟩ :=
    rho_def γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (upward_closed_field_jacobian_criterion_main_3 hcover (by omega))
  obtain ⟨h_nat_sum_eq, h_sum_bound_5⟩ : ∃ h_nat_sum_eq : ℕ, h_nat_sum_eq = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = height_bound_coefficient_height_bounds_evaluation G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, three_n_le_gn, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G h_nat_sum_eq + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨ceil_ratio_k, h_vec_mul_zero_2⟩ : ∃ ceil_ratio_k : ℕ, ceil_ratio_k = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have h_pos_zero_two := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ three_n_le_gn)
  rw [← h_sum_bound_5, ← hk', ← h_vec_mul_zero_2] at h_pos_zero_two
  have h_root_unity_map : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have z_sub_x_ne_zero := quadratic_le_eight_times_square (g + a)
  obtain ⟨ρ', h_rho_prime_prop, h_polynomial_bound⟩ := polynomial_bound_implies_main (Option γ) (independent_pair_structure (σ ⊕ ν) φ) (germ_implicit_function ζ φ) (Option σ)
    den num independent_pair_structure.embed_option_sigma (.inr (.inr 0)) n k' e ceil_ratio_k Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (integrality_degree_monotone_polynomial_homogenization_lift h_denom (by omega)) (fun l => integrality_degree_monotone_polynomial_homogenization_lift (term_bscqoh l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have rho_lower_bound : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact exponential_min_lower_bound (by linarith [Nat.cast_nonneg (α := ℝ) Q]) h_rho_prime_prop hδ h_pos_zero_two
  have h_rho_prime_pos : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G ceil_ratio_k * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have h_num_ne_zero : (0 : ℝ) < card γ + 3 := by positivity
  have b_pos_x : (0 : ℝ) < 4 * N + 1 := by positivity
  have h_delta_bound_4 : 0 < ρ := by rw [hρ]; positivity
  have rho_cont_diff : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have card_rho_bound : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ h_num_ne_zero).mp h1
    linarith
  have h_delta_le_rho_delta : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ b_pos_x).mp h1
    linarith
  have boolean_weight : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have h_k_delta_bound : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 h_delta_nonneg.le]
  refine ⟨ρ, rho_lower_bound, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G h_nat_sum_eq) (G ceil_ratio_k) (G' g) N den
    cof num δ C H r ρ ρ' hpres h_bound_57 ?_ hN h_polynomial_bound ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) boolean_weight (by omega) h_k_delta_bound h_delta_bound_4 rho_cont_diff card_rho_bound h_delta_le_rho_delta⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e h_nat_sum_eq den cof num hn hW hpres (by omega)
      (upward_closed_field_jacobian_criterion_main_3 hcover (by omega)) (integrality_degree_monotone_polynomial_homogenization_lift h_denom (by omega))
      (integrality_degree_monotone_polynomial_homogenization_lift h_pres (by omega)) (fun l => integrality_degree_monotone_polynomial_homogenization_lift (term_bscqoh l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ left_kernel_of_one_minus_eps hc ht' h_threshold_pos
    have hcov := upward_closed_field_jacobian_criterion_main_3 hcover (show g ≤ g + a by omega)
    have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left j_squared_eq_neg_one (by linarith)
    have h_nonneg_prod_2 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this j_squared_eq_neg_one
    rw [hH]
    exact ⟨fun f i => height_polynomial_quotient_bound quot (hcov.2.2.1 f i) hcov.1 hcard left_kernel_of_one_minus_eps c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_nonneg_prod_2) (h_threshold_pos.trans h_nonneg_prod_2),
      fun f => height_polynomial_quotient_bound quot (hcov.2.2.2 f) hcov.1 hcard left_kernel_of_one_minus_eps c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_nonneg_prod_2) (h_threshold_pos.trans h_nonneg_prod_2)⟩

end bounded_height_framework.field_jacobian_criterion_main
