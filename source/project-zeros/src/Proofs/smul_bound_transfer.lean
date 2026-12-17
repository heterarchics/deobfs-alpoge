module

public import Proofs.zmod_tuple_bijections
public import Proofs.three_point_sieve
public import Proofs.cone_divergence_independence
public import Proofs.equidistribution_mean_bound
public import Proofs.ball_truncation_lattice
public import Proofs.signed_support_pairing_inverse

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.smul_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem scaled_vanishing_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {u : w.A.M.F} {R : ℝ} (hu : step_function_threshold_probabilistic_independence_bounds u R) (t : ℝ≥0) :
    step_function_threshold_probabilistic_independence_bounds (t • u) (t * R) := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, NNReal.coe_zero, zero_mul]
    exact iterated_step.zero_is_bounded_equidistribution_approximation
  · have height_of_finite_family_nonneg : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, fun a ha => ?_⟩
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, neg_div, mul_div_cancel_left₀ _ height_of_finite_family_nonneg.ne']
      exact h1
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht]
      apply h2
      rw [gt_iff_lt, lt_div_iff₀ height_of_finite_family_nonneg, mul_comm]
      exact ha

private theorem smul_witness_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (st α))
    (wt : σ → ℝ≥0) (M : ℝ≥0) (hwt : ∀ α, wt α ≤ M) (c : ℝ≥0) (g : Γ → ∀ α, ZMod (Q α)) (hg : uniform_fiber_cardinality g) :
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul c (matrix_word_data.preimage_2 g hg (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (wt α) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (c * (Fintype.card σ * M * sc.G)) (c * (Fintype.card σ * M * sc.e)) := by
  intro X hX
  have hG : 0 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have indep_transfer : uniform_random_variable fun o => g (X o) := matrix_word_data.composition_preserves_property_predicate_height_bounds hg X hX
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => g (X o) α := additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun α o => g (X o) α) indep_transfer
  choose u hu hd using fun α => (J α).toapproximation_structure_field_sieve_construction.approx _ (proper_analytic_action_4 α)
  refine ⟨c • span_of_finset_pairwise Finset.univ (fun α => wt α • u α), ?_, ?_⟩
  · have height_product_bound_height_invariance_and_dependence : step_function_threshold_probabilistic_independence_bounds (span_of_finset_pairwise Finset.univ (fun α => wt α • u α)) (∑ α : σ, (wt α : ℝ) * sc.G) :=
      finset_sum_relation (r := fun x a => step_function_threshold_probabilistic_independence_bounds x a) iterated_step.zero_is_bounded_equidistribution_approximation
        (fun x a y b hx hy => hx.box hy) (fun α _ => scaled_vanishing_bound (hu α).range (wt α))
    have hsum : (∑ α : σ, (wt α : ℝ) * sc.G) ≤ Fintype.card σ * M * sc.G := by
      calc (∑ α : σ, (wt α : ℝ) * sc.G) ≤ ∑ _α : σ, (M : ℝ) * sc.G :=
            Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hwt α) hG
        _ = Fintype.card σ * M * sc.G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have r_nonneg : 0 ≤ (∑ α : σ, (wt α : ℝ) * sc.G) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (wt α).2 hG
    refine (scaled_vanishing_bound height_product_bound_height_invariance_and_dependence c).mono ?_
    exact mul_le_mul_of_nonneg_left hsum c.2
  · change dist (c • span_of_finset_pairwise Finset.univ (fun α => wt α • u α))
      (c • span_of_finset_pairwise Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α)) ≤ _
    rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
    refine mul_le_mul_of_nonneg_left ?_ c.2
    calc dist (span_of_finset_pairwise Finset.univ (fun α => wt α • u α)) (span_of_finset_pairwise Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α))
        ≤ ∑ α : σ, dist (wt α • u α) (wt α • (J α).Y fun o => g (X o) α) := dist_weighted_avg_le_sum_dist _ _ _
      _ = ∑ α : σ, (wt α : ℝ) * dist (u α) ((J α).Y fun o => g (X o) α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
      _ ≤ ∑ _α : σ, (M : ℝ) * sc.e := Finset.sum_le_sum fun α _ =>
          mul_le_mul (by exact_mod_cast hwt α) (hd α) dist_nonneg M.2
      _ = Fintype.card σ * M * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem uniform_exponent_existence_smul_bounds : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.field_sieve_data sc (Q i) a) (v : option_int_type),
      matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (filter_construction_from_bijective (κ := κ) J v)) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 2) := by
  refine ⟨4, ?_⟩
  intro w sc g hE Θ hΘ h_scaled_bound_le_threshold κ m hm h_m_le_theta kappa_le_theta ϖ R h_sc_bound_2 hR Q _ a J v
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have he : sc.e ≤ (sc.T ^ 4)⁻¹ := hE.beta_T_bounds.1.1
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  set K : ℝ := 4 * ((κ * (m + 1) : ℕ) * (m : ℝ)) with hK
  have opaque_proposition_trivial_proof : K ≤ sc.T := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * Θ := by push_cast; linarith
    have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : K ≤ 4 * (Θ * (2 * Θ) * Θ) := by
      rw [hK]; push_cast
      have := mul_le_mul kappa_le_theta (by push_cast at hm1; exact hm1) (by positivity) (by linarith)
      have := mul_le_mul this h_m_le_theta hm0 (by positivity)
      nlinarith
    have h2 : 4 * (Θ * (2 * Θ) * Θ) ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      calc 4 * (Θ * (2 * Θ) * Θ) = Θ ^ 3 * 8 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) h3
        _ = Θ ^ 4 := by ring
    linarith
  have h_aeval_eq_submodule : (mk_renaming_perm v : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
  have h_nonneg_cast_2 : (0 : ℝ) ≤ mk_renaming_perm v := (mk_renaming_perm v).2
  have hwt : ∀ α : is_norm_on_R2 κ m, (m : ℝ≥0) - (α.2 : ℕ) ≤ (m : ℝ≥0) := fun α => tsub_le_self
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have key : matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (filter_construction_from_bijective (κ := κ) J v))
      (mk_renaming_perm v * (Fintype.card (is_norm_on_R2 κ m) * (m : ℝ≥0) * sc.G)) (mk_renaming_perm v * (Fintype.card (is_norm_on_R2 κ m) * (m : ℝ≥0) * sc.e)) := by
    cases v with
    | none =>
      exact smul_witness_bound (Γ := ultrametric_germ_davenport (κ := κ) Q) (fun α : is_norm_on_R2 κ m => J (Fin.rev α.2)) _ _ hwt _ zmod_tuple_reverse_index
        (bijective_implies_surjective_on_fintype bijective_index_reversal)
    | some b =>
      exact smul_witness_bound (Γ := ultrametric_germ_davenport (κ := κ) Q) (fun α : is_norm_on_R2 κ m => J α.2) _ _ hwt _ (zmod_polynomial_update b)
        (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective b))
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have h_min_spec : 0 ≤ sc.G := by linarith
  have hR' : mk_renaming_perm v * (Fintype.card (is_norm_on_R2 κ m) * (m : ℝ≥0) * sc.G) ≤ (R : ℝ) / ϖ := by
    rw [hcard, le_div_iff₀ h_varpi_ne_zero]
    have h1 : (mk_renaming_perm v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) ≤ K * sc.G := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.G := by positivity
      nlinarith
    have h2 : K * sc.G ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right (opaque_proposition_trivial_proof.trans h_ideal_gen_prop) h_min_spec
    have h3 : sc.G * sc.G * ϖ ≤ R := by nlinarith
    have h4 : 0 ≤ (mk_renaming_perm v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) := by positivity
    nlinarith
  have h_k_exists_2 : mk_renaming_perm v * (Fintype.card (is_norm_on_R2 κ m) * (m : ℝ≥0) * sc.e) ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
    rw [hcard]
    have h1 : (mk_renaming_perm v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.e) ≤ K * sc.e := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.e := by positivity
      nlinarith
    have valuation_subring_integral : 0 < sc.T := by linarith
    have h2 : K * sc.e ≤ sc.T * (sc.T ^ 4)⁻¹ :=
      mul_le_mul opaque_proposition_trivial_proof he he0.le valuation_subring_integral.le
    have h3 : sc.T * (sc.T ^ 4)⁻¹ = sc.T ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg valuation_subring_integral.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h4 : sc.T ^ (-(3 : ℝ)) ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := key X hX
  exact ⟨u, hu.mono hR', hd.trans h_k_exists_2⟩

end spectral_character_approximation.Filter.smul_bounds
