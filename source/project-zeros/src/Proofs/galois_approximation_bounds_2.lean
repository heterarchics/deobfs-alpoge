module
public import Proofs.good_reduction_approximation
public import Proofs.combined_jacobian_construction
public import Proofs.galois_valuation_combining
public import Proofs.pairwise_independence_sum
public import Proofs.unit_lift_group_equivariance
public import Proofs.modular_decomposition_lemmas
public import Proofs.submodule_measure_validity
public import Proofs.projection_contraction_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

namespace base_case_and_polynomial_bound

theorem polynomial_log_bound_by_power {d supported_by_K_only G e : ℝ} (hd : 1 ≤ d) (d_hyp : d ≤ G) (hc1 : 1 ≤ supported_by_K_only) (power_series_homogenized_eval : supported_by_K_only ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + supported_by_K_only * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := by
  have h_min_spec : 0 < G := by linarith
  have moller_character_formula : 0 < d := by linarith
  have hS0 : 0 < d * (G + 2) := by positivity
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hx0 : 0 < 2 * (d * (G + 2)) / e := by positivity
  have hx1 : 1 ≤ 2 * (d * (G + 2)) / e := by
    rw [le_div_iff₀ he]; nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * (d * (G + 2)) / e) := Real.log_nonneg hx1
  have nonvanishing_log_representation : Real.log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := by
    have h1 := Real.log_le_sub_one_of_pos hx0
    have h2 : 2 * (d * (G + 2)) / e ≤ 4 * G ^ 2 / e := by
      apply div_le_div_of_nonneg_right _ he.le; linarith
    linarith
  have h_iso : G * G ≤ G ^ 6 := by
    calc G * G = G ^ 2 := by ring
      _ ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have gram_det_to_integrality : G ^ 6 ≤ G ^ 6 / e := le_div_self (by positivity) he he1
  have hI0 : 0 ≤ d * G + supported_by_K_only * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) := by
    have : 0 ≤ supported_by_K_only * d * (d * (G + 2)) := by positivity
    have := mul_nonneg this h_log_nonneg_59
    nlinarith
  have hI : d * G + supported_by_K_only * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤ 9 * G ^ 6 / e := by
    have h1 : supported_by_K_only * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤
        G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) := by
      apply mul_le_mul _ nonvanishing_log_representation h_log_nonneg_59 (by positivity)
      apply mul_le_mul _ hS hS0.le (by positivity)
      exact mul_le_mul power_series_homogenized_eval d_hyp moller_character_formula.le (by linarith)
    have h2 : G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 8 * (G ^ 6 / e) := by ring
    have h3 : d * G ≤ G * G := mul_le_mul_of_nonneg_right d_hyp h_min_spec.le
    have h4 : 9 * G ^ 6 / e = 9 * (G ^ 6 / e) := by ring
    rw [h4]; linarith
  have hA : d * (8 * (d * (G + 2)) * d ^ 3 *
      (d * G + supported_by_K_only * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) ≤
      G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) := by
    apply mul_le_mul d_hyp _ (by positivity) h_min_spec.le
    apply mul_le_mul _ hI hI0 (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ moller_character_formula.le d_hyp 3) (by positivity) (by positivity)
    linarith
  have hB : G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 = 144 * G ^ 12 / e ^ 4 := by
    field_simp; ring
  have h_pow_bound_22 : (144 : ℝ) ≤ G ^ 8 := by
    calc (144 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hC : 144 * G ^ 12 ≤ G ^ 20 := by
    calc 144 * G ^ 12 ≤ G ^ 8 * G ^ 12 := mul_le_mul_of_nonneg_right h_pow_bound_22 (by positivity)
      _ = G ^ 20 := by ring
  have h_e2_nonneg : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hA (by positivity)
    _ = 144 * G ^ 12 / e ^ 4 := hB
    _ ≤ G ^ 20 / e ^ 4 := div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ G ^ 20 / e ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) h_e2_nonneg
    _ = (G / e) ^ 20 := (div_pow G e 20).symm

theorem base_case_base_case_and_polynomial_bound (n : ℕ) : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem at_zero_is_zero_base_case_and_polynomial_bound (kronecker_delta_index : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) {E : product_finite_type → ZMod ((P : ℕ) ^ n)}
    (hE : uniform_random_variable E) : kronecker_delta_index.parallel_set P n 0 E = 0 := by
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set
  split_ifs with h7
  · have h := additive_combinatorics_sieve.Cone.cone_construction_smul (kronecker_delta_index.sys P h7) (base_case_base_case_and_polynomial_bound n) 0 hE
    rw [zero_smul] at h
    rw [h, Core.nnonneg_smul]
    exact normed_smul_metric_space.zero_smul' _
  · rfl

theorem sum_of_zero_is_zero_additive_combinatorics_sieve {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (s : Finset σ) :
    span_of_finset_pairwise s (fun _ => (0 : X)) = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, op_zero_right]

theorem of_empty_finset {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (u : σ → X) :
    span_of_finset_pairwise (∅ : Finset σ) u = 0 := by
  unfold span_of_finset_pairwise
  simp

end base_case_and_polynomial_bound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

open Classical in
theorem approximation_existence_bound_galois_approximation_and_cone_norm {sc : sieve_parameter_context} {ν : Type} {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc i.1.2 (reindexed_Q i.1.1) (a i.1)) (hc : w.supported_by_K_only ≤ sc.T) (γ : ν)
    {X : product_finite_type → vec_mod_q w.D (reindexed_Q γ)} (hX : uniform_random_variable X) :
    ∃ P ∈ sc.ω.S, ∃ E : (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun o τ' => E τ' o) ∧
      |norm_from_origin (w.truncated_sum_operator restrict_theta_to_j J γ X) - norm_from_origin (span_of_finset_pairwise (Finset.univ.filter fun τ' => (γ, τ') ∈ restrict_theta_to_j)
        fun τ' => w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  have he0 := sc.chain_edge_lengths_positive
  have h_sc_lower_bound := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_algebra_map_eq : 0 ≤ 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T :=
    mul_nonneg (mul_nonneg (by positivity) he0.le) valuation_subring_integral.le
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  by_cases kernel_nonzero_2 : ∃ τ₀, (γ, τ₀) ∈ restrict_theta_to_j
  swap
  · push_neg at kernel_nonzero_2
    obtain ⟨schwarz_lemma_monotonicity, -, -, h_e_eq_zero, -⟩ := exists_power_r_divisors ((L ≃ₐ[ℚ] L) → ZMod ((P₀ : ℕ) ^ sc.n)) ∅
    refine ⟨P₀, hP₀, fun τ' o => schwarz_lemma_monotonicity o τ', h_e_eq_zero, ?_⟩
    have h1 : w.truncated_sum_operator restrict_theta_to_j J γ X = 0 := by
      unfold main_construction_data_additive_combinatorics_sieve.truncated_sum_operator
      rw [show (fun τ' => if h : (γ, τ') ∈ restrict_theta_to_j then (J ⟨(γ, τ'), h⟩).Y X else 0) = fun _ => 0 from
        funext fun τ' => dif_neg (kernel_nonzero_2 τ')]
      exact base_case_and_polynomial_bound.sum_of_zero_is_zero_additive_combinatorics_sieve _
    have h2 : (Finset.univ.filter fun τ' => (γ, τ') ∈ restrict_theta_to_j) = ∅ := by
      ext τ'; simp [kernel_nonzero_2 τ']
    rw [h1, h2, base_case_and_polynomial_bound.of_empty_finset]
    simpa [norm_from_origin] using h_algebra_map_eq
  obtain ⟨τ₀, h₀⟩ := kernel_nonzero_2
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := (J ⟨(γ, τ₀), h₀⟩).omega_is_valid
  have card_sum_bound_3 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, w.card_D_eq_finrank]; exact IsGalois.card_aut_eq_finrank ℚ L
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by
    have := sc.linear_log_cubic_bound; rw [le_div_iff₀ valuation_subring_integral] at this; linarith
  have he1 : sc.e ≤ 1 / 100 := by nlinarith
  have subordinate_pair := sc.t_upper_bound
  have h_tau_le_one_hundredth : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ valuation_subring_integral]; nlinarith
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h2 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := h1
  have h_bound_plus_kappa : (2 : ℝ) ≤ sc.Y := by
    have h := (sc.scaled_component_has P₀ hP₀).2
    have h2 : (2 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast P₀.2.two_le
    linarith
  have h_strict_witness : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have apply_extension := (J ⟨(γ, τ₀), h₀⟩).hat
  have h_log_inverse_eq := (J ⟨(γ, τ₀), h₀⟩).log_q_le_t
  have zero_character_bounded_denominator : (0 : ℝ) ≤ (reindexed_Q γ : ℝ) := Nat.cast_nonneg _
  have h_pow_ineq_10 : (8 : ℝ) ≤ (reindexed_Q γ : ℝ) := by
    have : 10 ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by nlinarith
    nlinarith
  have h_log_two_nonneg : 2 ≤ Real.log (reindexed_Q γ : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hde : (Fintype.card w.D : ℝ) * sc.e ≤ 1 / 2 := by
    have : (Fintype.card w.D : ℝ) * 2 ≤ sc.T := by nlinarith
    nlinarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun τ' => if h : (γ, τ') ∈ restrict_theta_to_j then (J ⟨(γ, τ'), h⟩).Y X else 0
  have ring_equiv_mul_div_identity : w.truncated_sum_operator restrict_theta_to_j J γ X = span_of_finset_pairwise Finset.univ x := rfl
  have h_min_spec : (0 : ℝ) ≤ sc.G := by linarith
  have hx0 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i).step_mean = 0 := by
    intro i _
    by_cases h : (γ, i) ∈ restrict_theta_to_j
    · simp only [x, dif_pos h]; exact main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w (J ⟨(γ, i), h⟩).toapproximation_structure_field_sieve_construction hX
    · simp only [x, dif_neg h]; exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  have hxA : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), w.approximation_sequence (x i) sc.G sc.G sc.e := by
    intro i _
    by_cases h : (γ, i) ∈ restrict_theta_to_j
    · simp only [x, dif_pos h]; exact (J ⟨(γ, i), h⟩).approx X hX
    · simp only [x, dif_neg h]
      exact ⟨0, submodule_measure_validity.mono submodule_measure_validity.zero_2 h_min_spec h_min_spec, by simp; exact he0.le⟩
  have hΛ := base_case_and_polynomial_bound.polynomial_log_bound_by_power moller_column_decomposition (hdc.trans (hc.trans subordinate_pair)) (moller_column_decomposition.trans hdc) (hc.trans subordinate_pair)
    (h_sc_lower_bound.trans subordinate_pair) he0 (by linarith)
  obtain ⟨-, hcomm⟩ := w.approximate_linear_combination_bound Finset.univ (N := Fintype.card w.D)
    (by rw [Finset.card_univ, card_sum_bound_3]) w.card_D_at_least_one x (fun _ => 1) sc.ω hω hx0 hxA (fun _ _ => le_rfl)
    (by linarith) h_min_spec he0 (by linarith) he0 rfl (hΛ.trans sc.scale_bound)
  have hn : ∀ τ' ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ restrict_theta_to_j), sc.ω.weight_exception_sum_bound sc.e fun P =>
      ∀ h : (γ, τ') ∈ restrict_theta_to_j, ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (fun o => lift_vec_to_O (w.basis_poly_term τ') (X o)) →
          dist (w.residual_map P ((J ⟨(γ, τ'), h⟩).Y X)) (w.omega_is_good.parallel_set P sc.n (a (γ, τ')) E) ≤ sc.e := by
    intro τ' hτ'
    have h := (Finset.mem_filter.1 hτ').2
    exact prime_weight_structure.weight_exception_sum_bound.mono _ ((J ⟨(γ, τ'), h⟩).names X hX) le_rfl fun P _ hP _ E hE => hP E hE
  have h_matrix_eq_2 := sc.ω.weight_condition_finset_sum _ (fun _ => sc.e) _ hn
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity _ h_matrix_eq_2 hcomm
  have card_frame_bound : ((Finset.univ.filter fun τ' => (γ, τ') ∈ restrict_theta_to_j).card : ℝ) ≤ Fintype.card w.D := by
    rw [← card_sum_bound_3]; exact_mod_cast Finset.card_filter_le _ _
  have h_log_cubed_eq_2 : ∑ h_sum_lt_one ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ restrict_theta_to_j), sc.e + sc.e < 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right card_frame_bound he0.le
    linarith
  obtain ⟨P, h_weighted_homog_sum, h_find_spec, hPc⟩ := prime_weight_structure.weight_exception_sum_bound.exists _ cubic_diophantine_bound_for_helper_fn h_log_cubed_eq_2
  simp only [one_smul] at hPc
  have h_mult_submult : P ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.2 h_weighted_homog_sum)
  have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have h_sigma_tau : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
  have frobenius_power_eq : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ (reindexed_Q γ : ℝ) / 10 := by nlinarith
  have hPQ : (P : ℕ) ^ sc.n ≤ reindexed_Q γ := by
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (reindexed_Q γ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have pos_power_term : (0 : ℝ) < (reindexed_Q γ : ℝ) := by linarith
  have h_sum_bound_3 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (reindexed_Q γ : ℝ) ≤ sc.τ := by
    rw [div_le_iff₀ pos_power_term]; push_cast
    have h1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      mul_le_mul_of_nonneg_left h_sigma_tau (by linarith)
    nlinarith
  obtain ⟨poly_map, span_eps_eq_span_h⟩ := w.existence_of_modular_bound h_mult_submult sc.n (q := fun _ : Unit => reindexed_Q γ) (reindexed_Q γ) hPQ (fun _ => le_rfl)
    (fun _ => X) (local_map_group_equivariance.unit_domain_lift hX)
  let E : (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n) := fun τ' => poly_map ((), τ')
  have hbij : Function.Bijective fun (g : Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) (τ' : L ≃ₐ[ℚ] L) =>
      g ((), τ') :=
    ⟨fun g₁ g₂ hg => funext fun i => congrFun hg i.2, fun g => ⟨fun i => g i.2, rfl⟩⟩
  have trunc_error_bound : uniform_random_variable (fun o τ' => E τ' o) := by
    have h1 := span_eps_eq_span_h.1
    exact modular_arithmetic_decomposition.bijection_preserves_independence (by convert h1) hbij
  have root_field_bound : ∀ τ', uniform_random_variable (E τ') := by
    intro τ'
    have h1 := span_eps_eq_span_h.1
    exact (indep_pi_iff.1 (by convert h1)).1 ((), τ')
  have good_reduction_field_sieve : ∀ τ', w.good_reduction_condition_field_sieve_construction P sc.n sc.τ (E τ') (fun o => lift_vec_to_O (w.basis_poly_term τ') (X o)) := by
    intro τ'
    refine ⟨root_field_bound τ', ?_⟩
    have h := span_eps_eq_span_h.2 () τ'
    simp only [← w.galois_action_equivariance] at h
    exact h.trans h_sum_bound_3
  have log_height_bound : ∀ τ', dist (w.residual_map P (x τ')) (w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E τ')) ≤ sc.e := by
    intro τ'
    by_cases h : (γ, τ') ∈ restrict_theta_to_j
    · simp only [x, dif_pos h]
      exact h_find_spec τ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) h (E τ') (good_reduction_field_sieve τ')
    · simp only [x, dif_neg h, w.projection_preserves_zero, ha0 _ h]
      rw [base_case_and_polynomial_bound.at_zero_is_zero_base_case_and_polynomial_bound w.omega_is_good P sc.n (root_field_bound τ')]
      exact (le_of_eq (dist_self _)).trans he0.le
  have hsum : dist (span_of_finset_pairwise Finset.univ fun τ' => w.residual_map P (x τ'))
      (span_of_finset_pairwise Finset.univ fun τ' => w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E τ')) ≤ Fintype.card w.D * sc.e := by
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    calc _ ≤ ∑ h_sum_lt_one : L ≃ₐ[ℚ] L, sc.e := Finset.sum_le_sum fun τ' _ => log_height_bound τ'
      _ = Fintype.card w.D * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_sum_bound_3]
  have hst : ∀ α, decreasing_truncated_sequence_prop sc.n (a (γ, α)) := by
    intro α
    by_cases h : (γ, α) ∈ restrict_theta_to_j
    · exact (J ⟨(γ, α), h⟩).iterative_join
    · rw [ha0 _ h]; exact base_case_and_polynomial_bound.base_case_base_case_and_polynomial_bound sc.n
  have h_homogeneous_in_set : ∀ α, (∀ i ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ restrict_theta_to_j), id i ≠ α) → a (γ, α) = 0 := by
    intro α hα
    by_contra hne'
    refine hα α (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) rfl
    by_contra hl
    exact hne' (ha0 _ hl)
  have hcone : (span_of_finset_pairwise (Finset.univ.filter fun τ' => (γ, τ') ∈ restrict_theta_to_j)
      fun τ' => w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E τ')) =
      span_of_finset_pairwise Finset.univ fun τ' => w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E τ') :=
    w.omega_is_good.sum_extension_by_zero_padding P sc.n (fun τ' => a (γ, τ')) hst E trunc_error_bound _ id (fun i _ j _ h => h) h_homogeneous_in_set
  refine ⟨P, h_weighted_homog_sum, E, trunc_error_bound, ?_⟩
  rw [hcone, ring_equiv_mul_div_identity, ← (w.projection_preserves_norm_and_component h_mult_submult (span_of_finset_pairwise Finset.univ x)).2]
  refine (symmetry_extension.norm_lipschitz_sieve_approximation_bounds_2_3 _ _).trans ?_
  refine (dist_triangle _ (span_of_finset_pairwise Finset.univ fun τ' => w.residual_map P (x τ')) _).trans ?_
  have hfin : 20 * (Fintype.card w.D : ℝ) * sc.e + sc.e + Fintype.card w.D * sc.e ≤
      100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
    rw [card_sum_bound_3]
    have h1 : 0 ≤ (Fintype.card w.D : ℝ) * sc.e := by positivity
    nlinarith
  exact (add_le_add hPc hsum).trans hfin

theorem approximate_sum_over_galois_decomposition [DecidableEq (L ≃ₐ[ℚ] L)] {sc : sieve_parameter_context} {ν : Type} {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc i.1.2 (reindexed_Q i.1.1) (a i.1)) (hc : w.supported_by_K_only ≤ sc.T) (γ : ν)
    {X : product_finite_type → vec_mod_q w.D (reindexed_Q γ)} (hX : uniform_random_variable X) :
    ∃ P ∈ sc.ω.S, ∃ s : Finset (L ≃ₐ[ℚ] L), (∀ τ', τ' ∈ s ↔ (γ, τ') ∈ restrict_theta_to_j) ∧
      ∃ E : (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun o τ' => E τ' o) ∧
      |norm_from_origin (w.truncated_sum_operator restrict_theta_to_j J γ X) - norm_from_origin (span_of_finset_pairwise s fun τ' => w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  obtain ⟨P, hP, E, hE, hb⟩ := approximation_existence_bound_galois_approximation_and_cone_norm w restrict_theta_to_j ha0 J hc γ hX
  refine ⟨P, hP, _, ?_, E, by convert hE, hb⟩
  intro τ'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm
