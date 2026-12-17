module

public import Proofs.large_sieve_condition
public import Proofs.sigma_decomposition_sum
public import Proofs.dependent_rational_approx
public import Proofs.log_weighted_sum_bound
public import Proofs.approximation_bound_galois
public import Proofs.rational_approx_sum_2
public import Proofs.bilinear_form_independence_2
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.lipschitz_reduction_sieve

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem fiberwise_to_total_sieve_bound (w : main_construction_data_additive_combinatorics_sieve L) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] {sc : sieve_parameter_context} {q : ∀ b, σ b → ℕ}
    [∀ b α, NeZero (q b α)] {a : ∀ b, σ b → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ b α, w.valuation_lifting sc (q b α) (a b α)) {R ε : ℝ} (D : β → ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card β : ℝ) * R ≤ sc.T) (hN : (Fintype.card (Σ b, σ b) : ℝ) ≤ sc.T)
    (supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (left_kernel_of_one_minus_eps : ∀ b, large_sieve_condition w (J b) R (D b) ε) :
    large_sieve_condition w (fun p : (Σ b, σ b) => J p.1 p.2) (2 * w.supported_by_K_only * Fintype.card β * R + 1)
      (∑ b, D b + w.supported_by_K_only * sc.T ^ 3) (4 * w.supported_by_K_only * (ε + 1 / sc.T)) := by
  classical
  intro X hX
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hc : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  obtain ⟨h_det_unit, hXI⟩ := (indep_pi_iff (E := X)).mp hX
  let C_times_plus_T_pow : (∀ p : (Σ b, σ b), vec_mod_q w.D (q p.1 p.2)) ≃ (∀ b, ∀ α : σ b, vec_mod_q w.D (q b α)) :=
    ⟨fun f b α => f ⟨b, α⟩, fun f p => f p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  let lie_algebra_map_structure : ∀ b, product_finite_type → ∀ α : σ b, vec_mod_q w.D (q b α) := fun b o α => X ⟨b, α⟩ o
  have b_in_k0 : uniform_random_variable fun o (b : β) => lie_algebra_map_structure b o := independent_family_measure.indep_equiv_map hX C_times_plus_T_pow
  obtain ⟨trunc_error_bound, aux_hypothesis_2⟩ := (indep_pi_iff (E := lie_algebra_map_structure)).mp b_in_k0
  have hD0 : ∀ b, 0 ≤ D b := by
    intro b
    obtain ⟨E, -, -, hE, -⟩ := exists_power_r_divisors (∀ α : σ b, vec_mod_q w.D (q b α)) ∅
    obtain ⟨y, hy, -⟩ := left_kernel_of_one_minus_eps b (fun α ω => E ω α) hE
    exact le_trans (Ext.functional_nonneg _ hy.fin) hy.ht
  let param_index_for_constant : ∀ b, (product_finite_type → ∀ α : σ b, vec_mod_q w.D (q b α)) → w.W.M.F := fun b E =>
    w.product_over_indexed_galois_families (J b) fun α ω => E ω α
  have h_diag_eq_pow : ∀ b, Eqv (param_index_for_constant b) := by
    intro b g' E hE
    show g' • span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [smul_finite_sum]
    congr 1
    funext α
    show g' • span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [smul_finite_sum]
    congr 1
    funext τ'
    exact (main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.output_satisfies w (J b α τ').toapproximation_structure_field_sieve_construction).eqv g' (fun ω => E ω α)
      (((indep_pi_iff (E := fun α ω => E ω α)).mp hE).1 α)
  have h_ring_int_ne_zero : ∀ b E, uniform_random_variable E → is_nonpositive_on_special_set (param_index_for_constant b E) := fun b E hE =>
    (main_construction_data_additive_combinatorics_sieve.conditional_expectation_measurable_field_galois_approximation w (J b) (fun α ω => E ω α)
      fun α => ((indep_pi_iff (E := fun α ω => E ω α)).mp hE).1 α).2.2
  have hreg : w.product_over_indexed_galois_families (fun p : (Σ b, σ b) => J p.1 p.2) X = span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (lie_algebra_map_structure b) := by
    haveI : w.W.IsDense := w.toExt.is_dense_field_ext
    have center_eq_comap := main_construction_data_additive_combinatorics_sieve.conditional_expectation_measurable_field_galois_approximation w (fun p : (Σ b, σ b) => J p.1 p.2) X h_det_unit
    obtain ⟨power_bound_property, hK, hmem, -⟩ := exists_normed_set_containing_family hXI (x := fun p => w.product_over_galois_family (J p.1 p.2) (X p))
      fun p => ⟨(center_eq_comap.1 p).2, (center_eq_comap.1 p).1⟩
    exact rational_approximation_error_bounds.sigma_decomposition_rational_approximation_error_bounds hK _ hmem
  rcases isEmpty_or_nonempty (Σ b, σ b) with he_exists | hNe
  ·
    have h0 : w.product_over_indexed_galois_families (fun p : (Σ b, σ b) => J p.1 p.2) X = 0 := by
      unfold main_construction_data_additive_combinatorics_sieve.product_over_indexed_galois_families
      rw [Finset.univ_eq_empty, finite_sum_empty_eq_zero]
    refine ⟨0, (Ext.IsRat.zero_2 (h := w.toExt)).mono (by positivity)
      (add_nonneg (Finset.sum_nonneg fun b _ => hD0 b) (by positivity)), ?_⟩
    rw [h0, dist_self]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hK1 : (1 : ℝ) ≤ Fintype.card (Σ b, σ b) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty β := ⟨(Classical.arbitrary (Σ b, σ b)).1⟩
  have counting_le_one : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h_nb_le_t : (Fintype.card β : ℝ) ≤ sc.T := by nlinarith
  set δ : ℝ := 1 / sc.T ^ 2 with h_det_eq_6
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_det_eq_6, div_le_one (by positivity)]; nlinarith
  have nb_delta_le_one : (Fintype.card β : ℝ) * δ ≤ 1 / 100 := by
    have e : (Fintype.card β : ℝ) * δ = (Fintype.card β : ℝ) / sc.T * (1 / sc.T) := by
      rw [h_det_eq_6]; field_simp
    have h1 : (Fintype.card β : ℝ) / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact h_nb_le_t
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
    rw [e]
    calc (Fintype.card β : ℝ) / sc.T * (1 / sc.T) ≤ 1 * (1 / 100) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 100 := one_mul _
  obtain ⟨g, I, hId, hIn⟩ := aux_hypothesis_2.cardinality_injection_bound
  let is_bounded_element_bounded_integer_matrix_constructions : ∀ b, product_finite_type → ∀ α : σ b, vec_mod_q w.D (q b α) := fun b => loc_action g (lie_algebra_map_structure b)
  have proper_analytic_action_7 : ∀ b, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions b) := fun b => (trunc_error_bound b).loc_action g
  have hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ (w.supported_by_K_only * R) (D b + w.supported_by_K_only * R * Real.log (2 * R / δ)) ∧
      dist y₀ (param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ≤ (w.supported_by_K_only + 1) * (ε * √(Fintype.card (σ b))) + δ ∧ norm_from_origin (proj_onto_set y₀) ≤ δ :=
    fun b => valuation_transform_cover.approx_rat_with_bound w (h_ring_int_ne_zero b _ (proper_analytic_action_7 b))
      (left_kernel_of_one_minus_eps b (fun α ω => is_bounded_element_bounded_integer_matrix_constructions b ω α) (proper_analytic_action_7 b)) hR hδ hδ1
  obtain ⟨y, hyR, h_directed⟩ := rational_approximation_error_bounds.dependent_rational_approximation w param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero
    (fun b => D b + w.supported_by_K_only * R * Real.log (2 * R / δ))
    (fun b => (w.supported_by_K_only + 1) * (ε * √(Fintype.card (σ b))) + δ) is_bounded_element_bounded_integer_matrix_constructions proper_analytic_action_7 hy₀ I hIn hId
  set sum_product_decomposition_property : ℝ := w.supported_by_K_only * R + 2 * δ - 2 with lie_alg_def
  have h_weights_transform : 1 ≤ sum_product_decomposition_property := by rw [lie_alg_def]; nlinarith
  have key : ∀ b, ∃ countable_alg_closed : w.W.M.F, w.finite_step_range_condition countable_alg_closed ∧ step_function_is_staircase countable_alg_closed δ (sum_product_decomposition_property + 2) ∧
      w.rat_integral_def countable_alg_closed ≤ D b + w.supported_by_K_only * R * Real.log (2 * R / δ) ∧ dist countable_alg_closed (y b) ≤ 2 * δ ∧ |countable_alg_closed.step_mean| ≤ 2 * δ := by
    intro b
    obtain ⟨countable_alg_closed, h1, h2, h3, h4, h5⟩ := (hyR b).quantize_step hδ (R' := sum_product_decomposition_property + 2) (by rw [lie_alg_def]; linarith)
    exact ⟨countable_alg_closed, h1, ⟨h2.1, h2.2.1, h2.2.2⟩, h3, h4, h5⟩
  choose qq hq using key
  set S : ℝ := (Fintype.card β : ℝ) * (sum_product_decomposition_property + 2) with h_s_def_2
  have h_foldr_zero := fold_sum_bound w hδ hδ1 h_weights_transform (N := Fintype.card β) (S := S) rfl
    (Finset.univ.toList.map qq) (by simp) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨(hq i).1, (hq i).2.1⟩)
  have hsum : ∀ f : w.W.M.F → ℝ, ((Finset.univ.toList.map qq).map f).sum = ∑ b, f (qq b) := fun f => by
    rw [List.map_map]
    exact Finset.sum_map_toList _ _
  have hlen : (Finset.univ.toList.map qq).length = Fintype.card β := by simp
  have hne' : Finset.univ.toList.map qq ≠ [] := by
    simpa using (Finset.univ_nonempty (α := β)).ne_empty
  have hbq : (Finset.univ.toList.map qq).foldr (· ⊞₂ ·) 0 = span_of_finset_pairwise Finset.univ qq := rfl
  rw [hbq, hlen] at h_foldr_zero
  obtain ⟨hfin, h_shifted_arg_fin, w_fin_result⟩ := h_foldr_zero
  have hm := h_shifted_arg_fin hne'
  have hr : probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds (span_of_finset_pairwise Finset.univ qq) S := ⟨hm.2.1, hm.2.2⟩
  have h_sieve_weight_2 : |(span_of_finset_pairwise Finset.univ qq).step_mean| ≤ 2 * Fintype.card β * δ := by
    rw [show (span_of_finset_pairwise Finset.univ qq).step_mean = ∑ b, (qq b).step_mean from sum_zero_mean (h := w.tomasking_structure) _ _]
    calc |∑ b, (qq b).step_mean| ≤ ∑ b, |(qq b).step_mean| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.2
      _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let w_measure : w.geometric_data := ⟨∅, fun _ => filtration_data_field_galois_approximation.o, fun p => (w.pair_equiv_fin_mul p).rank_zero_eq_zero⟩
  have error_nonzero : ∀ z : w.W.M.F, w.corrected_integral_def w_measure z = w.rat_integral_def z := fun z => by simp [masking_structure.corrected_integral_def, w_measure]
  have h_approx_bound_24 : w.rat_integral_def (span_of_finset_pairwise Finset.univ qq) ≤ ∑ b, D b +
      Fintype.card β * (w.supported_by_K_only * R * Real.log (2 * R / δ)) +
      Fintype.card β * (w.supported_by_K_only * S * Real.log (2 * S / δ)) := by
    have h := w_fin_result w_measure
    rw [hsum] at h
    simp only [error_nonzero] at h
    have h2 : ∑ b, w.rat_integral_def (qq b) ≤ ∑ b, (D b + w.supported_by_K_only * R * Real.log (2 * R / δ)) :=
      Finset.sum_le_sum fun b _ => (hq b).2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have hS' : S = Fintype.card β * (w.supported_by_K_only * R + 2 * δ) := by rw [h_s_def_2, lie_alg_def]; ring
  have hk_node_component := rational_approximation_error_bounds.log_weighted_sum_cubic_bound h_sc_lower_bound hc supported_by_k_3 hR counting_le_one hRT h_det_eq_6 hS'
  have boolean_component_weight := Ext.IsRat.is_rat_of hfin hr
  refine ⟨g⁻¹ • (span_of_finset_pairwise Finset.univ qq).is_rat_of, main_construction_data_additive_combinatorics_sieve.IsRat.g w (boolean_component_weight.mono ?_ ?_) g⁻¹, ?_⟩
  ·
    have h1 : S ≤ w.supported_by_K_only * Fintype.card β * R + 2 * Fintype.card β * δ := by rw [hS']; ring_nf; rfl
    have h2 : 0 ≤ w.supported_by_K_only * Fintype.card β * R := by positivity
    linarith
  · linarith
  · have hB : g • span_of_finset_pairwise Finset.univ (fun b => param_index_for_constant b (lie_algebra_map_structure b)) = span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b) := by
      rw [smul_finite_sum]
      congr 1
      funext b
      exact h_diag_eq_pow b g (lie_algebra_map_structure b) (trunc_error_bound b)
    rw [hreg, ← _root_.dist_smul g, smul_inv_smul, hB]
    have hq_mem : dist (span_of_finset_pairwise Finset.univ qq) (span_of_finset_pairwise Finset.univ y) ≤ 2 * Fintype.card β * δ := by
      calc dist (span_of_finset_pairwise Finset.univ qq) (span_of_finset_pairwise Finset.univ y) ≤ ∑ b, dist (qq b) (y b) := dist_weighted_avg_le_sum_dist _ _ _
        _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.1
        _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h_val_ideal : dist (span_of_finset_pairwise Finset.univ qq).is_rat_of (span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b)) ≤
        √(∑ b, ((w.supported_by_K_only + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2) + Fintype.card β * δ +
          4 * Fintype.card β * δ := by
      have h1 := dist_triangle (span_of_finset_pairwise Finset.univ qq).is_rat_of (span_of_finset_pairwise Finset.univ qq)
        (span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b))
      have h2 := dist_triangle (span_of_finset_pairwise Finset.univ qq) (span_of_finset_pairwise Finset.univ y)
        (span_of_finset_pairwise Finset.univ fun b => param_index_for_constant b (is_bounded_element_bounded_integer_matrix_constructions b))
      have h3 : dist (span_of_finset_pairwise Finset.univ qq).is_rat_of (span_of_finset_pairwise Finset.univ qq) = |(span_of_finset_pairwise Finset.univ qq).step_mean| :=
        dist_eq_abs_of_projection (h := w.tomasking_structure) _
      linarith
    have hsq : ∑ b, ((w.supported_by_K_only + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
        2 * (w.supported_by_K_only + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
      have house_one_le_one_house_function_and_theta_polynomials : ∀ b, ((w.supported_by_K_only + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
          2 * (w.supported_by_K_only + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2 := by
        intro b
        have hs : √(Fintype.card (σ b) : ℝ) ^ 2 = Fintype.card (σ b) := Real.sq_sqrt (Nat.cast_nonneg _)
        have e : ((w.supported_by_K_only + 1) * (ε * √(Fintype.card (σ b)))) ^ 2 =
            (w.supported_by_K_only + 1) ^ 2 * ε ^ 2 * √(Fintype.card (σ b) : ℝ) ^ 2 := by ring
        rw [hs] at e
        nlinarith [sq_nonneg ((w.supported_by_K_only + 1) * (ε * √(Fintype.card (σ b))) - δ)]
      calc ∑ b, ((w.supported_by_K_only + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2
          ≤ ∑ b, (2 * (w.supported_by_K_only + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2) :=
            Finset.sum_le_sum fun b _ => house_one_le_one_house_function_and_theta_polynomials b
        _ = 2 * (w.supported_by_K_only + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have h_sum_bound_3 := rational_approximation_error_bounds.sqrt_linear_error_bound h_sc_lower_bound hc hε hK1 (Nat.cast_nonneg _) h_nb_le_t h_det_eq_6
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hsq
    linarith

end spectral_character_approximation.prime_sum_bounded_measurable
