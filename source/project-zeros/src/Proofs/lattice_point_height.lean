module
public import Proofs.weighted_sum_sieve_data
import Proofs.house_automorphism_invariance
import Proofs.house_bound_density
import Proofs.siegel_mass_inequality
import Proofs.field_energy_height_bound
import Proofs.injective_avoiding_finite_set
import Proofs.galois_approximation_existence
import Proofs.discriminant_quadratic_bound

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

open Classical in
theorem existence_of_lattice_point_with_height_bound (hI : sieve_data_structure_field_galois_approximation w ω n T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B j approximation_step_frobenius_approximation_convergence b k V cN D)
    (h3 : 3 * τ ≤ tau_val) (u : 𝓞 L)
    (hu : ∀ v, approximation_step_frobenius_approximation_convergence • u ≠ ((cN v : ℤ) : 𝓞 L)) (hu_basis : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (height_eq_one_when_in_ring : 1 ≤ t) (ht : t ≤ homogeneous_approximation) {Θ : Type} [Fintype Θ] (Z : product_finite_type → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : probability_x (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ tau_val / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_is_integral_2 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, measurable_wrt (V (some γ)) Z) :
    ∃ y : w.W.M.F, is_step_function_matrix_step_filtration_foundations y (ceiling_w_squared_T_squared homogeneous_approximation T) ∧ dist y (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3 ∧
      k * weighted_sum_with_integral n b j approximation_step_frobenius_approximation_convergence A₀ t - 2 * error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.mk_step_function_data.local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois (approximation_step_frobenius_approximation_convergence • u))) y (ceiling_w_squared_T_squared homogeneous_approximation T) := by
  have hT := hI.hT
  have hk := hI.hk
  have homogeneous_approx_bound := hI.homogeneous_approx_bound
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have valuation_subring_integral : (0 : ℝ) < T := by linarith only [hT]
  have hR1 : 1 ≤ R := by nlinarith only [hI.approx_bound_2, sq_nonneg (homogeneous_approximation * T)]
  have hB0 : 0 ≤ B := le_trans (w.functional_nonneg (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have c_choice_2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have h_l_nonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, c_choice_2, h_l_nonneg]
  have h_intro_var_19 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ 2 * T := by
    rw [one_point_weighted_sum_probabilistic_independence_bounds.H]
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · have h1 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h0
      calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log h1 hΘ
        _ = 2 * T := Real.log_exp _
  have pfaffian_as_determinant_of_submatrix : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith only [hT])
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith only [pfaffian_as_determinant_of_submatrix, hs0, hT]
  have h_mul_le_26 : √(2 * T) ≤ T := by nlinarith only [pfaffian_as_determinant_of_submatrix, hs0, hT]
  have h_apply_3 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ √(2 * T) ^ 2 := by rw [pfaffian_as_determinant_of_submatrix]; exact h_intro_var_19
  have h_s_gt : 0 < √(2 * T) * t := by positivity
  have nonvanishing_log_representation : Real.log (√(2 * T) * t) ≤ √(2 * T) * t - 1 := Real.log_le_sub_one_of_pos h_s_gt
  have hceil : homogeneous_approximation ^ 2 * T ^ 2 ≤ (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) := Nat.le_ceil _
  have h_ceiling_le_r : (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) ≤ R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ homogeneous_approximation ^ 2 * T ^ 2 by positivity)
    unfold ceiling_w_squared_T_squared
    linarith only [this, hI.approx_bound_2]
  have hR₀ : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) + 3 ≤ (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) := by
    have h1 : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) ≤ t * 20 * √(2 * T) * (√(2 * T) * t) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [nonvanishing_log_representation])
      positivity
    have h2 : t * 20 * √(2 * T) * (√(2 * T) * t) = 40 * t ^ 2 * T := by nlinarith only [pfaffian_as_determinant_of_submatrix]
    have h3 : t ^ 2 ≤ homogeneous_approximation ^ 2 := by nlinarith only [ht, height_eq_one_when_in_ring]
    have h4 : 40 * homogeneous_approximation ^ 2 * T + 3 ≤ homogeneous_approximation ^ 2 * T ^ 2 := by
      have h_indep_family_2 : 40 * T + 1 ≤ T ^ 2 := by nlinarith only [hT]
      have etale_lifting_3 : 3 ≤ homogeneous_approximation ^ 2 := by nlinarith only [homogeneous_approx_bound]
      have := mul_le_mul_of_nonneg_left h_indep_family_2 (sq_nonneg homogeneous_approximation)
      nlinarith only [this, etale_lifting_3]
    nlinarith only [h1, h2, h3, h4, hceil, hT]
  obtain ⟨y, hyf, hyI, hyh, h_directed, -, h_y_exists_4⟩ := approximation_with_local_constraints w one_point_weighted_sum_probabilistic_independence_bounds.1 hσ h_apply_3 height_eq_one_when_in_ring hR₀
  have h_height_le_r : w.rat_integral_def y ≤ R := by
    have h_log_height_nonneg_4 : 0 ≤ t * √(2 * T) + t + 1 := by positivity
    have h1 : w.supported_by_K_only * (t * √(2 * T) + t + 1) ≤ T * (t * √(2 * T) + t + 1) :=
      mul_le_mul_of_nonneg_right hI.supported_by_k_3 h_log_height_nonneg_4
    have h2 : t * √(2 * T) ≤ homogeneous_approximation * T := mul_le_mul ht h_mul_le_26 hs0 (by linarith only [homogeneous_approx_bound])
    have h3 : T * (t * √(2 * T) + t + 1) ≤ T * (homogeneous_approximation * T + homogeneous_approximation + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, ht]) valuation_subring_integral.le
    have h4 : T * (homogeneous_approximation * T + homogeneous_approximation + 1) ≤ homogeneous_approximation ^ 2 * T ^ 2 := by
      have h_prod_nonneg : 0 ≤ homogeneous_approximation * T := by nlinarith only [hT, homogeneous_approx_bound]
      have ha := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ homogeneous_approximation by linarith only [homogeneous_approx_bound]) h_prod_nonneg
      have hb : homogeneous_approximation ≤ homogeneous_approximation * T := by nlinarith only [hT, homogeneous_approx_bound]
      have hc : 1 ≤ homogeneous_approximation * T := by nlinarith only [hT, homogeneous_approx_bound]
      have inv_k_sq_cancel : homogeneous_approximation * T + homogeneous_approximation + 1 ≤ homogeneous_approximation ^ 2 * T := by nlinarith only [ha, hb, hc]
      have := mul_le_mul_of_nonneg_left inv_k_sq_cancel valuation_subring_integral.le
      nlinarith only [this]
    linarith only [hyh, h1, h3, h4, hI.approx_bound_2]
  have h_coeff_bound_2 := sieve_extension_and_house_invariance.house_invariance_on_ring_of_integers approximation_step_frobenius_approximation_convergence u
  obtain ⟨E₁, h_cond, hlast, hz, mul_inv_cancel_2, h_eval_vanishes, radius_bound, h_extra_28⟩ := sieve_extension_and_house_invariance.extend_sieve_configuration w cN D hI.hg hI.hfin hT hk hR1 hB0
    hI.hR hI.hD hI.nonvanishing_log_representation hI.supported_by_k_3 h_entropy_bound_8 hI.hΛ (approximation_step_frobenius_approximation_convergence • u) hu (by rw [h_coeff_bound_2]; exact hu_basis) y hyf hyI h_ceiling_le_r h_height_le_r
  have log_house_bound_2 : ∀ v, Real.log (1 + NumberField.house (((approximation_step_frobenius_approximation_convergence • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    intro v
    have height_bound_with_discriminant_height_and_lattice_definitions := NumberField.house_nonneg ((u : L))
    have hc0 : 0 ≤ |(cN v : ℝ)| := abs_nonneg _
    have hle : NumberField.house (((approximation_step_frobenius_approximation_convergence • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        NumberField.house (u : L) + |(cN v : ℝ)| := by
      have e : (((approximation_step_frobenius_approximation_convergence • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((approximation_step_frobenius_approximation_convergence • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans (le_of_eq ?_)
      rw [h_coeff_bound_2, NumberField.house_intCast]
      push_cast
      rw [abs_neg]
    have hpos : 0 < 1 + NumberField.house (((approximation_step_frobenius_approximation_convergence • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) := by
      have := NumberField.house_nonneg (((approximation_step_frobenius_approximation_convergence • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)
      linarith only [this]
    have h1 : 1 + NumberField.house (((approximation_step_frobenius_approximation_convergence • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        (1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|) := by nlinarith only [hle, height_bound_with_discriminant_height_and_lattice_definitions, hc0]
    calc Real.log (1 + NumberField.house (((approximation_step_frobenius_approximation_convergence • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
        ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) := Real.log_le_log hpos h1
      _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * T ^ 2 := by linarith only [hu_basis, hI.nonvanishing_log_representation v]
  have hcol := ω.weight_condition_finset_sum (Finset.univ : Finset (Fin k))
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ =>
      nonvanishing_at_place w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (log_house_bound_2 v)
  have h_weight_sum_5 := ω.weight_condition_finset_sum (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.almost_every v
  have sum_bound_le_eighth : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have h_x_lower_bound : 500 ≤ X := by rw [hX]; nlinarith only [transition_matrix_existence, hS]
    have mul_support_subset : T ≤ X := by rw [hX]; nlinarith only [transition_matrix_existence, hS, hR1, hB0, hT]
    have k_le_x_pow_nine : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [transition_matrix_existence, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.h_lambda_positive]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have iterated_tower_bounds_2 : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [mul_support_subset, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [h_entropy_bound_8, mul_support_subset]
      have hB : 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) ≤ 2 * X * (3 * X ^ 2) :=
        mul_le_mul hA iterated_tower_bounds_2 (by positivity) (by positivity)
      exact mul_le_mul k_le_x_pow_nine hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have bounded_height_and_index_main_implication : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, bounded_height_and_index_main_implication, h_x_lower_bound]
    linarith only [h1, h2, hΛ]
  have h_log_cubed_eq_2 : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * field_energy_function w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, h_extra_28, h0, sum_bound_le_eighth]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_extra_28, h0, sum_bound_le_eighth]
  obtain ⟨P, h_weighted_homog_sum, ⟨⟨hinj, h_membership⟩, h_surj_2⟩, h_surj⟩ :=
    prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω hI.injective_mod_p h_weight_sum_5) hcol)
      (additive_combinatorics_sieve.Field.field_galois_approximation.large_sieve_inequality_additive_combinatorics_sieve_2 w ω hI.hω E₁).2) h_log_cubed_eq_2
  obtain ⟨poly_map, span_eps_eq_span_h⟩ := hI.evasion_condition P h_weighted_homog_sum
  have h_e1_nonneg : 0 ≤ e₁ := le_trans dist_nonneg (h_membership ⟨0, by omega⟩ (Finset.mem_univ _) poly_map span_eps_eq_span_h)
  have cl_plus_aj_bound := sieve_extension_and_house_invariance.main_inequality_large hI h3 h_weighted_homog_sum poly_map span_eps_eq_span_h hinj (fun v => h_membership v (Finset.mem_univ _) poly_map span_eps_eq_span_h) u
    (fun v => h_surj_2 v (Finset.mem_univ _)) height_eq_one_when_in_ring ht Z one_point_weighted_sum_probabilistic_independence_bounds hΘ κ hκ A₀ h_is_integral_2 hA E₁ h_cond hlast hz
    (by rw [h_eval_vanishes]; exact h_y_exists_4 P (hI.hω h_weighted_homog_sum)) h_surj
  have h_witt_in_filter : ∀ v : Fin k, E₁.g v.castSucc = D.g v := fun v => by rw [E₁.cast, h_cond, hI.hg]
  have hnc := additive_combinatorics_sieve.discriminant_increment_inequality D E₁.tomatrix_step_function_data_structure h_witt_in_filter hz mul_inv_cancel_2 (p := ((0 : L), (1 : L))) (by simp)
  have hgl : E₁.g (Fin.last k) = toF (upper_unipotent_matrix_field_valuation_galois (approximation_step_frobenius_approximation_convergence • u)) := by rw [E₁.cast, hlast]
  rw [hgl, h_eval_vanishes, radius_bound] at hnc
  have hny : norm_from_origin y ≤ 3 + homogeneous_approximation * √(2 * T) := by
    have hF0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.W Z) := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
    have hF : norm_from_origin (kernel_quotient_path_construction w.W Z) ^ 2 = entropy_decomposition_determinant.probabilistic_independence_bounds.H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds.1
    have hFs : norm_from_origin (kernel_quotient_path_construction w.W Z) ≤ √(2 * T) := by
      rw [← Real.sqrt_sq hF0]
      exact Real.sqrt_le_sqrt (by rw [hF]; exact h_intro_var_19)
    have height_of_finite_family_nonneg : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith only [height_eq_one_when_in_ring])
    have hn : norm_from_origin (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ homogeneous_approximation * √(2 * T) := by
      rw [normed_smul_metric_space.norm_smul_nnreal, height_of_finite_family_nonneg]
      exact mul_le_mul ht hFs hF0 (by linarith only [homogeneous_approx_bound])
    have distance_triangle_ineq := dist_triangle y (t.toNNReal • kernel_quotient_path_construction w.W Z) 0
    simp only [norm_from_origin] at distance_triangle_ineq hn ⊢
    linarith only [distance_triangle_ineq, hn, h_directed]
  have norm_nonneg_shifted : 0 ≤ norm_from_origin y := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
  have norm_sq_bound_8 : norm_from_origin y ^ 2 ≤ 18 + 4 * homogeneous_approximation ^ 2 * T := by
    have h1 : norm_from_origin y ^ 2 ≤ (3 + homogeneous_approximation * √(2 * T)) ^ 2 := pow_le_pow_left₀ norm_nonneg_shifted hny 2
    have h2 : (3 + homogeneous_approximation * √(2 * T)) ^ 2 ≤ 2 * 9 + 2 * (homogeneous_approximation ^ 2 * √(2 * T) ^ 2) := by
      nlinarith only [sq_nonneg (3 - homogeneous_approximation * √(2 * T))]
    rw [pfaffian_as_determinant_of_submatrix] at h2
    linarith only [h1, h2]
  have h_error_bound_5 : 0 ≤ error_term_bound_additive_combinatorics_sieve homogeneous_approximation T tau_val (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold error_term_bound_additive_combinatorics_sieve entropy_growth_bound
    positivity
  have h_alg_map_nonzero : 10 * homogeneous_approximation ^ 2 * T + 1 ≤ error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold error_bound_expression_additive_combinatorics_sieve
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * homogeneous_approximation * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [h_e1_nonneg]
      have : 0 ≤ homogeneous_approximation := by linarith only [homogeneous_approx_bound]
      positivity
    linarith only [h_error_bound_5, this]
  have h_busemann_retraction_2 : 10 ^ 6 ≤ homogeneous_approximation ^ 2 * T := by nlinarith only [homogeneous_approx_bound, hT]
  have hD : norm_from_origin ((E₁.h w.W.mass).support_pair ((0 : L), (1 : L))) ^ 2 = norm_from_origin (E₁.tomatrix_step_function_data_structure.mk_step_function_data.support_pair ((0 : L), (1 : L))) ^ 2 := rfl
  rw [← hD] at hnc
  have hA : (norm_from_origin ((E₁.h w.W.mass).support_pair ((0 : L), (1 : L))) ^ 2 - norm_from_origin (D.mk_step_function_data.support_pair ((0 : L), (1 : L))) ^ 2) / 2 -
      norm_from_origin y ^ 2 ≤ D.mk_step_function_data.local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois (approximation_step_frobenius_approximation_convergence • u))) y (ceiling_w_squared_T_squared homogeneous_approximation T) := hnc
  have hG : 2 * k * weighted_sum_with_integral n b j approximation_step_frobenius_approximation_convergence A₀ t - error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm_from_origin ((E₁.h w.W.mass).support_pair ((0 : L), (1 : L))) ^ 2 - norm_from_origin (D.mk_step_function_data.support_pair ((0 : L), (1 : L))) ^ 2 := cl_plus_aj_bound
  refine ⟨y, hyI, h_directed, ?_⟩
  linarith only [hG, hA, norm_sq_bound_8, h_alg_map_nonzero, h_busemann_retraction_2]

end additive_combinatorics_sieve.Field.field_galois_approximation
