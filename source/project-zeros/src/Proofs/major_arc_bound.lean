module

public import Proofs.sieve_weighted_measure
public import Proofs.rational_approximation_projection
public import Proofs.additive_comb_sieve
public import Proofs.weighted_integral_cone
public import Proofs.rational_approx_predicate
public import Proofs.approximate_linear_combination
public import Proofs.entropy_norm_bounds
public import Proofs.cone_divergence_independence
public import Proofs.radius_log_inequalities
public import Proofs.product_metric_distance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem major_arc_bound_outer_measure_approximation_bounds {sc : sieve_parameter_context} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (q α) (s α)) {B : ∀ α, product_finite_type → ZMod (q α)} (hB : uniform_random_variable fun ω α => B α ω)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : product_finite_type → Γ}
    (hV : Loc V) (special_repr_impl : H V ≤ sc.T) (x : w.A.M.F) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hP : sc.ω.weight_exception_sum_bound (1 / 4) fun P =>
      ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω α => E α ω) →
        (∀ α, probability_x (fun ω => E α ω ≠ slice_by_fixed_q _ (lift_vec_to_O (B α)) ω) ≤ sc.τ) →
        inner_product_form (w.A.field_map P x) (kernel_quotient_path_construction (w.A.res P) V) ≤
          A * inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (s α) (E α)) (kernel_quotient_path_construction (w.A.res P) V) + δ) :
    inner_product_form x (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ≤
      A * inner_product_form (w.multi_sieve_apply J B) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) + δ + 100 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  set N := Fintype.card σ with h_n_def
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
  have he1 : sc.e ≤ 1 / 100 := h_ramification_tower.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans h_ideal_gen_prop
  have sqrt_sq_eq : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have t_positive : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_mul_le_26 : 1 ≤ √sc.T := by nlinarith only [sqrt_sq_eq, t_positive, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_mul_le_26, t_positive, sqrt_sq_eq]
  set f := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V with h_def_f
  have h_norm_sq_eq_h : norm_from_origin f ^ 2 = H V := norm_sq_W_eq_H hV
  have symplectic_denominator_bound_polynomial : 0 ≤ norm_from_origin f := norm_nonneg_normed_cone_structure_3 f
  have bounded_integer_matrix_span : norm_from_origin f ≤ √sc.T := by nlinarith only [h_norm_sq_eq_h, special_repr_impl, sqrt_sq_eq, symplectic_denominator_bound_polynomial, t_positive]
  have h_equiv_2 : ∀ (P : Nat.Primes) (a b : w.A.M.F), inner_product_form a b ≤ inner_product_form (w.A.field_map P a) (w.A.field_map P b) := by
    intro P a b
    have h1 := dist_sq_expansion_normed_cone_structure a b
    have h2 := dist_sq_expansion_normed_cone_structure (w.A.field_map P a) (w.A.field_map P b)
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at h2
    have h3 := w.dist_nonexpanding_under P a b
    have h4 := dist_nonneg (x := w.A.field_map P a) (y := w.A.field_map P b)
    nlinarith
  have exists_good_approximation : ∀ P ∈ sc.ω.S, ∃ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω α => E α ω) ∧
      ∀ α, probability_x (fun ω => E α ω ≠ slice_by_fixed_q _ (lift_vec_to_O (B α)) ω) ≤ sc.τ := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have h_find_spec : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 h_diag _
    have log_height_nonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec
    have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * q α := fun α => by
      have := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h1 := hle α
      have zero_character_bounded_denominator : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
      have g_nonzero_tau := sc.tau_positive_2
      have hτ1 : sc.τ ≤ 1 := by
        have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
        have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact sc.tau_le_bound_2.trans (pow_le_one₀ h0 h1)
      have h2 : sc.τ * q α ≤ q α := by nlinarith
      have h3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ q α := h1.trans h2
      exact_mod_cast h3
    obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := independent_mod_reduction hB hm
    refine ⟨E, trunc_error_bound, fun α => (sorted_enumeration_tail α).trans ?_⟩
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ zero_character_bounded_denominator]
    exact hle α
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h_sieve_vanishes : w.multi_sieve_apply J B = 0 := by
      unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply span_of_finset_pairwise
      simp [Finset.univ_eq_empty]
    obtain ⟨P, h_weighted_homog_sum, h_closed_ball_prop⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω hP (by norm_num)
    obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := exists_good_approximation P h_weighted_homog_sum
    have valuation_compat_3 : (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (s α) (E α)) = 0 := by
      unfold span_of_finset_pairwise
      simp [Finset.univ_eq_empty]
    have h1 := h_closed_ball_prop E trunc_error_bound sorted_enumeration_tail
    rw [valuation_compat_3] at h1
    have h2 : inner_product_form (0 : (w.A.res P).M.F) (kernel_quotient_path_construction (w.A.res P) V) = 0 := by simp
    have h3 : inner_product_form (0 : w.A.M.F) f = 0 := by simp
    have h4 : inner_product_form x f ≤ inner_product_form (w.A.field_map P x) (kernel_quotient_path_construction (w.A.res P) V) := by
      rw [← projection_commutes_with_local_section P hV]
      exact h_equiv_2 P x f
    have valuation_bound_submodule_2 : (N : ℝ) = 0 := by simp [h_n_def, Fintype.card_eq_zero]
    rw [h_sieve_vanishes, h3, valuation_bound_submodule_2]
    rw [h2] at h1
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have e_le_n_times_e : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_ramification_tower (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have three_n_le_gn : 10 * (N : ℝ) ≤ sc.G := hN.trans h_ideal_gen_prop
  have nested_projection : ∀ α, uniform_random_variable (B α) := independent_projection_additive_combinatorics_sieve hB
  obtain ⟨approx_comb_bound_2, hcomm⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (B α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (nested_projection α)) (fun α _ => (J α).approx _ (nested_projection α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (log_bound_le_lambda hG he he1 hN1 three_n_le_gn sc.scale_bound)
  simp only [one_smul] at approx_comb_bound_2 hcomm
  obtain ⟨positive_dot_set, d_pow_d_pos⟩ : ∃ b : ℝ, b = (N : ℝ) * sc.G + 2000 * N * (N * (sc.G + 2)) *
      Real.log (2 * (N * (sc.G + 2)) / sc.e) := ⟨_, rfl⟩
  have h_build_mf_eq : w.approximation_sequence (w.multi_sieve_apply J B) (2 * (N * (sc.G + 2))) positive_dot_set (20 * N * sc.e) := by
    rw [d_pow_d_pos]
    exact approx_comb_bound_2
  obtain ⟨cross_coefficient_bilinear_form, hBf⟩ : ∃ b : ℝ, b = 2000 * (√sc.T + 1) := ⟨_, rfl⟩
  have hf : w.approximation_sequence f (10 * √sc.T ^ 2 / sc.e) cross_coefficient_bilinear_form sc.e := by
    rw [hBf]
    exact local_field_predicate_bound w hV h_mul_le_26 he (by linarith) (by rw [sqrt_sq_eq]; exact special_repr_impl)
  have h_norm_bound_42 : norm_from_origin (w.multi_sieve_apply J B) ≤ 2 * N * √sc.T := by
    have h1 := additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_weight Finset.univ fun α => (J α).Y (B α)
    have h2 : ∑ α ∈ Finset.univ, norm_from_origin ((J α).Y (B α)) ≤ ∑ _α ∈ Finset.univ, 2 * √sc.T :=
      Finset.sum_le_sum fun α _ => (J α).ball_bounds w (nested_projection α)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_n_def] at h2
    have h3 : norm_from_origin (w.multi_sieve_apply J B) = norm_from_origin (span_of_finset_pairwise Finset.univ fun α => (J α).Y (B α)) := rfl
    linarith
  obtain ⟨u, h_u_exists_2⟩ : ∃ u, u = sc.G / sc.e := ⟨_, rfl⟩
  have h_u_fourth_bound : u * sc.e = sc.G := by rw [h_u_exists_2, div_mul_cancel₀ _ he.ne']
  have hu : 10 ^ 4 ≤ u := by rw [h_u_exists_2, le_div_iff₀ he]; linarith only [he1, hG]
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hΛ : u ^ 20 ≤ sc.ω.Λ := by rw [h_u_exists_2]; exact sc.scale_bound
  have h_unipotent_radical_subgroup : 100 * sc.G ≤ u := by nlinarith [h_u_fourth_bound, he1, hu0]
  have hu2 : 10 ^ 8 ≤ u ^ 2 := by nlinarith [hu]
  have h_n_g_bound : (N : ℝ) * (sc.G + 2) ≤ sc.G * sc.G := by
    have h1 := mul_le_mul (show (N : ℝ) ≤ sc.G / 10 by linarith) (show sc.G + 2 ≤ 2 * sc.G by linarith)
      (by linarith) (by linarith)
    have h2 := mul_self_nonneg sc.G
    linarith
  have h_sq_bound_5 : sc.G * sc.G ≤ u ^ 2 := by
    have algebra_map_eq : sc.G ≤ u := by linarith
    have h1 := mul_le_mul algebra_map_eq algebra_map_eq (by linarith) (by linarith)
    nlinarith only [h1]
  have h_witness_52 : (N : ℝ) * (sc.G + 2) ≤ u ^ 2 := h_n_g_bound.trans h_sq_bound_5
  obtain ⟨multiplicative_submultiplicative, hSp⟩ : ∃ S : ℝ, S = 3 * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨delta_positive, h_delta_in_p⟩ : ∃ d : ℝ, d = sc.e / 100 := ⟨_, rfl⟩
  have mapped_resultant_ne_zero : 0 < delta_positive := by rw [h_delta_in_p]; positivity
  have hS1 : 2 * (N * (sc.G + 2)) + 2 * delta_positive ≤ multiplicative_submultiplicative := by rw [hSp, h_delta_in_p]; linarith
  have h_mem_span_4 : 10 * √sc.T ^ 2 / sc.e ≤ 10 * u := by
    rw [sqrt_sq_eq, h_u_exists_2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_ideal_gen_prop he.le) (by norm_num)
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * delta_positive ≤ multiplicative_submultiplicative := by
    have h1 := mul_le_mul_of_nonneg_left hu hu0.le
    have h2 : u * u = u ^ 2 := by ring
    rw [hSp, h_delta_in_p]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hrp⟩ := w.sum_approximation_with_local_control h_build_mf_eq hf mapped_resultant_ne_zero hS1 hS2
  obtain ⟨K, h_k_def⟩ : ∃ K : ℝ, K = sc.e / (8 * multiplicative_submultiplicative) := ⟨_, rfl⟩
  have h_pos_mult_submult : 0 < multiplicative_submultiplicative := by rw [hSp]; positivity
  have hK : 0 < K := by rw [h_k_def]; positivity
  have h_scale_equality : 8 * multiplicative_submultiplicative * K = sc.e := by rw [h_k_def]; field_simp
  have h_log_cubed_eq_2 : (positive_dot_set + cross_coefficient_bilinear_form + 2000 * multiplicative_submultiplicative * (2 * multiplicative_submultiplicative / delta_positive)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    have hpos : 0 < 2 * (N * (sc.G + 2)) / sc.e := by positivity
    have nonvanishing_log_representation := Real.log_le_sub_one_of_pos hpos
    have h_log_nonneg_59 : 0 ≤ Real.log (2 * (N * (sc.G + 2)) / sc.e) :=
      Real.log_nonneg (by
        have h1 := mul_le_mul hN1 hG (by norm_num) (by linarith)
        rw [le_div_iff₀ he]; linarith)
    have h_cubic_identity : u ^ 3 * sc.e = u ^ 2 * sc.G := by rw [← h_u_fourth_bound]; ring
    have hA : 2 * (N * (sc.G + 2)) / sc.e ≤ 2 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ he]; linarith
    have h_nu_in_lattice : (N : ℝ) ≤ u := by linarith
    have hB1 : 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) ≤
        2000 * u * u ^ 2 * (2 * u ^ 3) := by
      have a1 : 2000 * (N : ℝ) ≤ 2000 * u := by linarith
      have a2 : 2000 * (N : ℝ) * (N * (sc.G + 2)) ≤ 2000 * u * u ^ 2 :=
        mul_le_mul a1 h_witness_52 (by positivity) (by positivity)
      exact mul_le_mul a2 (by linarith) h_log_nonneg_59 (by positivity)
    have etale_lifting_3 : (N : ℝ) * sc.G ≤ u ^ 2 := by
      have h0 : (0 : ℝ) ≤ N := by positivity
      linarith
    have h_dot_set_le_2 : positive_dot_set ≤ u ^ 2 + 4000 * u ^ 6 := by
      rw [d_pow_d_pos]
      have : 2000 * u * u ^ 2 * (2 * u ^ 3) = 4000 * u ^ 6 := by ring
      linarith
    have h_aeval_transfer : cross_coefficient_bilinear_form ≤ 4000 * u := by rw [hBf]; linarith
    have hq3 : 2 * multiplicative_submultiplicative / delta_positive ≤ 600 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ mapped_resultant_ne_zero, hSp, h_delta_in_p]; linarith
    have det_diophantine : 2000 * multiplicative_submultiplicative * (2 * multiplicative_submultiplicative / delta_positive) ≤ 3600000 * u ^ 5 := by
      have := mul_le_mul_of_nonneg_left hq3 (by positivity : (0 : ℝ) ≤ 2000 * multiplicative_submultiplicative)
      have bounded_height_and_index_main_implication : 2000 * (3 * u ^ 2) * (600 * u ^ 3) = 3600000 * u ^ 5 := by ring
      rw [hSp] at this ⊢
      linarith
    have hp2 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp1 : u ^ 1 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have p_ge_five : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at hp1
    have hHs : positive_dot_set + cross_coefficient_bilinear_form + 2000 * multiplicative_submultiplicative * (2 * multiplicative_submultiplicative / delta_positive) ≤ 10 ^ 7 * u ^ 6 := by linarith
    have h_compact : K * u ^ 20 ≤ K * sc.ω.Λ := mul_le_mul_of_nonneg_left hΛ hK.le
    have k_u_pow_eq : K * u ^ 20 = sc.G * u ^ 17 / 24 := by
      rw [h_k_def, hSp, ← h_u_fourth_bound]; field_simp; ring
    have u_one_one_eq_one : 10 ^ 8 ≤ u ^ 11 := by
      have := pow_le_pow_left₀ (by norm_num) hu 11
      norm_num at this
      linarith
    have reduction_coordinate_height_dichotomy : 0 ≤ u ^ 6 := by positivity
    have apply_bound_lemma : u ^ 6 * 10 ^ 8 ≤ u ^ 17 := by
      have := mul_le_mul_of_nonneg_left u_one_one_eq_one reduction_coordinate_height_dichotomy
      have h_complexity_bound_8 : u ^ 6 * u ^ 11 = u ^ 17 := by ring
      linarith
    have pow_lower_bound_2 : 100 * u ^ 17 ≤ sc.G * u ^ 17 := mul_le_mul_of_nonneg_right hG (by positivity)
    rw [div_le_iff₀ (mul_pos hK (lt_of_lt_of_le (by positivity) hΛ))]
    linarith
  have h_matrix_eq_2 : sc.ω.weight_exception_sum_bound (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O (B α)) →
        dist (w.A.field_map P ((J α).Y (B α))) (w.parallel_set P sc.n (s α) E) ≤ sc.e :=
    prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O (B α)) →
        dist (w.A.field_map P ((J α).Y (B α))) (w.parallel_set P sc.n (s α) E) ≤ sc.e)
      fun α _ => (J α).names (B α) (nested_projection α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_n_def] at h_matrix_eq_2
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hP h_matrix_eq_2) hcomm)
    (prime_weight_structure.weight_exception_sum_bound.mono sc.ω (hrp sc.ω K hK) h_log_cubed_eq_2 fun _ _ h => h)
  obtain ⟨P, h_weighted_homog_sum, ⟨⟨h_closed_ball_prop, h_find_spec⟩, hPc⟩, h_divides_2⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω cubic_diophantine_bound_for_helper_fn (by linarith)
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := exists_good_approximation P h_weighted_homog_sum
  set polynomial_expression_quadratic_form_packing_bounds := kernel_quotient_path_construction (w.A.res P) V with poly_expr
  have hrf : w.A.field_map P f = polynomial_expression_quadratic_form_packing_bounds := projection_commutes_with_local_section P hV
  have h_norm_eq : norm_from_origin polynomial_expression_quadratic_form_packing_bounds = norm_from_origin f := by rw [← hrf, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
  set pop := w.multi_sieve_apply J B with h_pop_def
  set C := span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (s α) (E α) with h_c_def_2
  set bounded_matrix_approximation_condition := span_of_finset_pairwise Finset.univ fun α => w.A.field_map P ((J α).Y (B α)) with matrix_approx_cond
  have s1 : inner_product_form x f ≤ inner_product_form (w.A.field_map P x) polynomial_expression_quadratic_form_packing_bounds := by rw [← hrf]; exact h_equiv_2 P x f
  have s2 : inner_product_form (w.A.field_map P x) polynomial_expression_quadratic_form_packing_bounds ≤ A * inner_product_form C polynomial_expression_quadratic_form_packing_bounds + δ := h_closed_ball_prop E trunc_error_bound sorted_enumeration_tail
  have cone_element_from_finset : dist C bounded_matrix_approximation_condition ≤ N * sc.e := by
    have h1 := spectral_character_approximation.product_metric_distance_bounds.product_metric_dist_bound_crt_reconstruction_and_entropy Finset.univ
      (fun α => w.parallel_set P sc.n (s α) (E α)) (fun α => w.A.field_map P ((J α).Y (B α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.parallel_set P sc.n (s α) (E α)) (w.A.field_map P ((J α).Y (B α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact h_find_spec α hα (E α) ⟨independent_projection_additive_combinatorics_sieve trunc_error_bound α, sorted_enumeration_tail α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_n_def] at h2
    linarith only [h1, h2]
  have h_weights_transform : dist bounded_matrix_approximation_condition (w.A.field_map P pop) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have h_bound_52 : dist C (w.A.field_map P pop) ≤ 22 * (N * sc.e) := by
    refine (dist_triangle C bounded_matrix_approximation_condition (w.A.field_map P pop)).trans ((add_le_add cone_element_from_finset h_weights_transform).trans ?_)
    linarith only [e_le_n_times_e, he]
  have main_theorem_chain_2_main_implication_chains : inner_product_form C polynomial_expression_quadratic_form_packing_bounds ≤ inner_product_form (w.A.field_map P pop) polynomial_expression_quadratic_form_packing_bounds + norm_from_origin polynomial_expression_quadratic_form_packing_bounds * dist C (w.A.field_map P pop) := by
    have h1 := inner_lipschitz_in_second_arg polynomial_expression_quadratic_form_packing_bounds C (w.A.field_map P pop)
    rw [inner_symm_normed_cone_structure polynomial_expression_quadratic_form_packing_bounds, inner_symm_normed_cone_structure polynomial_expression_quadratic_form_packing_bounds] at h1
    exact sub_le_iff_le_add'.mp h1
  have hd := h_divides_2.2
  rw [h_scale_equality] at hd
  have u1 : inner_product_form (w.A.field_map P pop) polynomial_expression_quadratic_form_packing_bounds ≤
      inner_product_form (w.A.field_map P y) polynomial_expression_quadratic_form_packing_bounds + norm_from_origin polynomial_expression_quadratic_form_packing_bounds * dist (w.A.field_map P pop) (w.A.field_map P y) := by
    have h1 := inner_lipschitz_in_second_arg polynomial_expression_quadratic_form_packing_bounds (w.A.field_map P pop) (w.A.field_map P y)
    rw [inner_symm_normed_cone_structure polynomial_expression_quadratic_form_packing_bounds, inner_symm_normed_cone_structure polynomial_expression_quadratic_form_packing_bounds] at h1
    exact sub_le_iff_le_add'.mp h1
  have primrec_snd_unpair : inner_product_form (w.A.field_map P y) polynomial_expression_quadratic_form_packing_bounds ≤
      inner_product_form (w.A.field_map P y) (w.A.field_map P z) + norm_from_origin (w.A.field_map P y) * dist polynomial_expression_quadratic_form_packing_bounds (w.A.field_map P z) := by
    have h1 := inner_lipschitz_in_second_arg (w.A.field_map P y) polynomial_expression_quadratic_form_packing_bounds (w.A.field_map P z)
    exact sub_le_iff_le_add'.mp h1
  have witt_vector_generator_root_height_bounds_3_2 : inner_product_form (w.A.field_map P y) (w.A.field_map P z) ≤ inner_product_form y z + sc.e / 2 := by
    have h1 := dist_sq_expansion_normed_cone_structure y z
    have h2 := dist_sq_expansion_normed_cone_structure (w.A.field_map P y) (w.A.field_map P z)
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at h2
    linarith only [h1, h2, hd]
  have u4 : inner_product_form y z ≤ inner_product_form pop z + norm_from_origin z * dist y pop := by
    have h1 := inner_lipschitz_in_second_arg z y pop
    rw [inner_symm_normed_cone_structure z, inner_symm_normed_cone_structure z] at h1
    exact sub_le_iff_le_add'.mp h1
  have h_snd_bound : inner_product_form pop z ≤ inner_product_form pop f + norm_from_origin pop * dist z f := by
    have h1 := inner_lipschitz_in_second_arg pop z f
    exact sub_le_iff_le_add'.mp h1
  have h_meet_step : (N : ℝ) ≤ N * sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_n_sc_e_bound : (N : ℝ) * sc.e ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ N)
    linarith only [this]
  have epsilon_minus_one_mem : dist y pop ≤ 21 * (N * sc.e) := by rw [h_delta_in_p] at hy; exact hy.trans (by linarith only [e_le_n_times_e, he])
  have hε2 : dist z f ≤ 2 * sc.e := by rw [h_delta_in_p] at hz; exact hz.trans (by linarith only [he])
  have hb1 : dist (w.A.field_map P pop) (w.A.field_map P y) ≤ 21 * (N * sc.e) := by
    rw [dist_comm]; exact (w.dist_nonexpanding_under P y pop).trans epsilon_minus_one_mem
  have hb2 : dist polynomial_expression_quadratic_form_packing_bounds (w.A.field_map P z) ≤ 2 * sc.e := by
    rw [← hrf]; exact (w.dist_nonexpanding_under P f z).trans (by rw [dist_comm]; exact hε2)
  have norm_bound_12 : norm_from_origin pop ≤ 2 * N * sc.T := by
    have : 2 * (N : ℝ) * √sc.T ≤ 2 * N * sc.T := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith only [this, h_norm_bound_42]
  have hny : norm_from_origin (w.A.field_map P y) ≤ 3 * N * sc.T := by
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    have h1 := dist_triangle y pop 0
    have h2 : norm_from_origin y = dist y 0 := rfl
    have h3 : norm_from_origin pop = dist pop 0 := rfl
    linarith only [h1, h2, h3, norm_bound_12, epsilon_minus_one_mem, h_n_sc_e_bound, h_meet_step, hN1]
  have hnz : norm_from_origin z ≤ 2 * sc.T := by
    have h1 := dist_triangle z f 0
    have h2 : norm_from_origin z = dist z 0 := rfl
    have h3 : norm_from_origin f = dist f 0 := rfl
    linarith only [h1, h2, h3, bounded_integer_matrix_span, hε2, hsq, he1, hT]
  have h_norm_le_t_2 : norm_from_origin polynomial_expression_quadratic_form_packing_bounds ≤ sc.T := by rw [h_norm_eq]; linarith only [bounded_integer_matrix_span, hsq]
  have valuation_subring_integral : 0 ≤ sc.T := by linarith only [hT]
  have valuation_subring_matrix_transfer : norm_from_origin polynomial_expression_quadratic_form_packing_bounds * dist C (w.A.field_map P pop) ≤ 22 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_norm_le_t_2 h_bound_52 dist_nonneg valuation_subring_integral
    linarith only [this]
  have lie_adjoint_and_bilinear_forms : norm_from_origin polynomial_expression_quadratic_form_packing_bounds * dist (w.A.field_map P pop) (w.A.field_map P y) ≤ 21 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_norm_le_t_2 hb1 dist_nonneg valuation_subring_integral
    linarith only [this]
  have gaussian_sum_period_domain : norm_from_origin (w.A.field_map P y) * dist polynomial_expression_quadratic_form_packing_bounds (w.A.field_map P z) ≤ 6 * (N * sc.e * sc.T) := by
    have := mul_le_mul hny hb2 dist_nonneg (by positivity)
    linarith only [this]
  have local_invariant_smooth : norm_from_origin z * dist y pop ≤ 42 * (N * sc.e * sc.T) := by
    have := mul_le_mul hnz epsilon_minus_one_mem dist_nonneg (by positivity)
    linarith only [this]
  have almost_finite_zeros : norm_from_origin pop * dist z f ≤ 4 * (N * sc.e * sc.T) := by
    have := mul_le_mul norm_bound_12 hε2 dist_nonneg (by positivity)
    linarith only [this]
  have intermediate_field_discriminant_bounds : sc.e / 2 ≤ N * sc.e * sc.T := by
    have : N * sc.e ≤ N * sc.e * sc.T := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith only [this, e_le_n_times_e, he]
  have hchain : inner_product_form C polynomial_expression_quadratic_form_packing_bounds ≤ inner_product_form pop f + 100 * (N * sc.e * sc.T) := by
    have h0 : 0 ≤ N * sc.e * sc.T := by positivity
    linarith only [main_theorem_chain_2_main_implication_chains, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, u4, h_snd_bound, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, local_invariant_smooth, almost_finite_zeros, intermediate_field_discriminant_bounds, h0]
  have hA' := mul_le_mul_of_nonneg_left hchain hA
  linarith only [s1, s2, hA']

end spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds
