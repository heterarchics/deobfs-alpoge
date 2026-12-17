module

public import Proofs.energy_estimate_sieve
public import Proofs.predicate_height_bounds
public import Proofs.admissible_parameters
public import Proofs.zmod_lift_independence
public import Proofs.rational_approximation_bounds_5
public import Proofs.signed_support_pairing_inverse

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem predicate_implies_scaled_inequality_component_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (h : shift_invariance_bounds y R D o) :
    approximable_by_ball y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

private theorem embedding_up_injective {σ Pl h_pl_type : Type} (e : root_continuity_and_factorization Pl h_pl_type σ) : Function.Injective e.up := by
  intro π π' h
  have h' := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact h'.1

private theorem height_bound_localized_box {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ} (v : ℤ) {X : product_finite_type → Box q} (hX : Loc X) {z : ℝ} (hz : 1 ≤ z) :
    H (fun o => e.box_sign_indicator v (X o)) ≤ (Fintype.card σ : ℝ) * z := by
  have hloc : Loc (fun o => e.box_sign_indicator v (X o)) := Loc.comp hX (e.box_sign_indicator v)
  have h1 := additive_combinatorics_sieve.entropy_upper_bound_log_card hloc
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  have hc : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ (embedding_up_injective e)
  have linear_le_tower : Real.log 2 ≤ z := by linarith [Real.log_two_lt_d9]
  have h_last_bound_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : (Fintype.card Pl : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ Fintype.card σ * z := by
    push_cast
    exact mul_le_mul hc linear_le_tower h_last_bound_3 (Nat.cast_nonneg _)
  linarith

theorem embedding_preserves_admissible_function_sieve {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {y : approximation_data_field_sieve_construction w (Box q)} {R D o z S S₁ radius_val : ℝ}
    (v : ℤ) (hr : matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (e.x_implies_M v y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (D + S₁ ^ 6 * Real.log S)
      (o + 3 * radius_val) := by
  have h_sub_ne_zero : (10 : ℝ) ^ 9 = 1000000000 := by norm_num
  have hS₁ : (1000000000 : ℝ) ≤ S₁ := h_sub_ne_zero ▸ hr.h_height_lower_bound_2
  have hS : (100 : ℝ) ≤ S := hr.s_lower_bound_2
  have h_s1_nonneg : 0 < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have complexification_tensor_lift : 1 ≤ Real.log S₁ := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ S₁ by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have hc := predicate_preserved_under_map (e.box_translation_preserves_uniform_fiber_cardinality v) h
  have hD' : D ≤ S / 10 ^ 9 := by
    have : S / 10 ^ 10 ≤ S / 10 ^ 9 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  have d6_le_64s : D ≤ D + S₁ ^ 6 * Real.log S := le_add_of_nonneg_right (by positivity)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have key : ∀ X : product_finite_type → Box q, (e.x_implies_M v y).Y X = (preimage_2 (e.rel_update v) (e.box_translation_preserves_uniform_fiber_cardinality v) y).Y X := by
      intro X
      have hconst : (fun o => e.box_sign_indicator v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
        funext o π
        exact isEmptyElim π
      show (preimage_2 (e.rel_update v) (e.box_translation_preserves_uniform_fiber_cardinality v) y).Y X ⊞₂
          (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => e.box_sign_indicator v (X o)) = _
      rw [hconst, W_const_eq_zero, entropy_decomposition_determinant.normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]
    have h0 : shift_invariance_bounds (e.x_implies_M v y) R D o := by
      intro X hX
      rw [key X]
      exact hc X hX
    refine predicate_monotone_upper_predicate_height_bounds h0 ?_ d6_le_64s (by linarith)
    have : 0 ≤ 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
    linarith
  ·
    set N := Real.sqrt (Fintype.card σ * z) with card_def_x
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have h_convolution_2 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    have hN1 : 1 ≤ N := by
      rw [card_def_x, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt h_convolution_2
    have hn_apply : N ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
    have h_contradiction : N ≤ S₁ := by nlinarith
    have hH : ∀ X : product_finite_type → Box q, uniform_random_variable X → H (fun o => e.box_sign_indicator v (X o)) ≤ N ^ 2 := by
      intro X hX
      rw [hn_apply]
      exact height_bound_localized_box e v hX.1 hz
    have ha := predicate_compose_map_bound hr 1 (by simp; linarith) (e.box_sign_indicator v) (σ := N) hN1 h_contradiction hH (by linarith) hD' hc
    have hl : Real.log (N / radius_val) ≤ 2 * Real.log S₁ := by
      have h_pos_n : 0 < N := by linarith
      have h1 : N / radius_val ≤ N * S₁ := by
        have := div_le_div_of_nonneg_left h_pos_n.le (by positivity : (0 : ℝ) < 1 / S₁) hr.delta_lower_bound
        simpa [div_div_eq_mul_div] using this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul h_pos_n.ne' h_s1_nonneg.ne'] at h2
      have h3 := Real.log_le_log h_pos_n h_contradiction
      linarith
    refine predicate_monotone_upper_predicate_height_bounds ha ?_ le_rfl (by norm_num)
    simp only [NNReal.coe_one, mul_one]
    have valuation_bound_submodule_2 : 0 ≤ N := by linarith
    have e1 : 20 * N * (1 + Real.log (N / radius_val)) ≤ 20 * N * (1 + 2 * Real.log S₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

private theorem approximation_by_manifold_point {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ} (v : ℤ) {X : product_finite_type → Box q} (hX : Loc X)
    (hT : zmod_equidistribution_main.sieve_condition sc) (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u (60 * Real.sqrt (Fintype.card σ) * Real.log sc.T) ∧
      dist u ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o)) ≤ 1 / sc.T := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) valuation_subring_integral
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  have complexification_tensor_lift : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have : Real.exp 1 ≤ (10 : ℝ) ^ 5000 :=
        (Real.exp_one_lt_d9.le.trans (by norm_num)).trans eval_sum_result
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have hconst : (fun o => e.box_sign_indicator v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
      funext o π
      exact isEmptyElim π
    refine ⟨0, ((IsRat.zero_2 w.f_prime_additive).range).mono (by positivity), ?_⟩
    rw [hconst, W_const_eq_zero, entropy_decomposition_determinant.normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, dist_self]
    positivity
  · set N := Real.sqrt (Fintype.card σ) with card_def_x
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hN1 : 1 ≤ N := by
      rw [card_def_x, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hcard
    have hn_apply : N ^ 2 = Fintype.card σ := Real.sq_sqrt (by linarith)
    have hH : H (fun o => e.box_sign_indicator v (X o)) ≤ N ^ 2 := by
      rw [hn_apply]
      simpa using height_bound_localized_box e v hX (le_refl (1 : ℝ))
    have hloc : Loc (fun o => e.box_sign_indicator v (X o)) := Loc.comp hX (e.box_sign_indicator v)
    obtain ⟨y, hy, h_directed, -⟩ := rational_approximation_of_family w.f_prime_additive hloc hN1 (δ := 1 / sc.T) (by positivity)
      (by rw [div_le_one h_t_pos_2]; exact analytic_approx) hH
    refine ⟨(1 : ℝ≥0) • y, ?_, ?_⟩
    · refine (hy.range.smul 1).mono ?_
      simp only [NNReal.coe_one, one_mul]
      have h_pos_n : 0 < N := by linarith
      have log_bound_26 : 2 * Real.log N ≤ Real.log sc.T / 1000 := by
        have h1 : Real.log (N ^ 2) ≤ Real.log (sc.T ^ (1 / 1000 : ℝ)) :=
          Real.log_le_log (by positivity) (hn_apply ▸ hM)
        rw [Real.log_pow, Real.log_rpow h_t_pos_2] at h1
        push_cast at h1
        linarith
      have log_height_division_bound : N / (1 / sc.T) = N * sc.T := by field_simp
      rw [log_height_division_bound, Real.log_mul h_pos_n.ne' h_t_pos_2.ne']
      have h_lambda_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
      nlinarith
    · rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
      simpa using h_directed

theorem embedding_satisfies {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (st α)) (hζ : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) (v : ℤ) (hT : zmod_equidistribution_main.sieve_condition sc)
    (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    approximable_by_ball (e.x_implies_M v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
      (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) ((Fintype.card σ + 3) / sc.T) := by
  intro X hX
  have hX' : uniform_random_variable fun o => e.rel_update v (X o) := composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality v) X hX
  have hc : ∀ α, uniform_random_variable fun o => e.rel_update v (X o) α := fun α =>
    ((indep_pi_iff (E := fun α o => e.rel_update v (X o) α)).1 hX').1 α
  have hap := fun α => (hζ α).approx _ (hc α)
  choose u hu hd using hap
  obtain ⟨p, hp, hpd⟩ := approximation_by_manifold_point (w := w) e v hX.1 hT hM
  have hU : step_function_threshold_probabilistic_independence_bounds (span_of_finset_pairwise Finset.univ u) (∑ _α : σ, sc.G) :=
    finset_sum_relation (r := fun x (a : ℝ) => step_function_threshold_probabilistic_independence_bounds x a) (IsRat.zero_2 w.f_prime_additive).range (fun _ _ _ _ hx hy => hx.box hy)
      (fun i _ => (hu i).range)
  have pairwise_disjoint_x : dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => (ζ α).Y fun o => e.rel_update v (X o) α) ≤
      ∑ _α : σ, 1 / sc.T :=
    (dist_weighted_avg_le_sum_dist _ _ _).trans (Finset.sum_le_sum fun α _ => hd α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU pairwise_disjoint_x
  refine ⟨entropy_decomposition_determinant.normed_smul_metric_space.box (span_of_finset_pairwise Finset.univ u) p, ?_, ?_⟩
  · refine (hU.box hp).mono ?_
    nlinarith [Real.sqrt_nonneg (Fintype.card σ)]
  · show dist _ (entropy_decomposition_determinant.normed_smul_metric_space.box (span_of_finset_pairwise Finset.univ fun α => (ζ α).Y fun o => e.rel_update v (X o) α)
      ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o))) ≤ _
    refine (dist_triangle _ (entropy_decomposition_determinant.normed_smul_metric_space.box (span_of_finset_pairwise Finset.univ u)
      ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o))) _).trans ?_
    have h1 := entropy_decomposition_determinant.measure_minkowski_constructions.dist_box_second_lipschitz (span_of_finset_pairwise Finset.univ u) p
      ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o))
    have h2 := entropy_decomposition_determinant.measure_minkowski_constructions.dist_box_second_lipschitz ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o))
      (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => (ζ α).Y fun o => e.rel_update v (X o) α)
    rw [entropy_decomposition_determinant.normed_smul_metric_space.op_commutativity _ (span_of_finset_pairwise Finset.univ u), entropy_decomposition_determinant.normed_smul_metric_space.op_commutativity _ (span_of_finset_pairwise Finset.univ _)] at h2
    have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
    have : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T ≤ (Fintype.card σ + 3) / sc.T := by
      have he : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T = (Fintype.card σ + 1) / sc.T := by ring
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) h_t_pos_2.le
    linarith

end spectral_character_approximation.canonical_submodule_pair
