module

public import Proofs.multidim_sieve_bounds
public import Proofs.multidimensional_sieve_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.diophantine_tight_error_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.global_zeta_properties

theorem scaling_approximation_bounds_3 {L : Type*} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {r R : ℝ} (hy : step_function_threshold_probabilistic_independence_bounds y r) (t : ℝ≥0)
    (hR : (t : ℝ) * r ≤ R) : (t • y).bounded_support_step R := by
  have hw : y.bounded_support_step r := by
    refine ⟨fun a ha => ?_, hy.2⟩
    exact top_unique (hy.1 ▸ y.anti ha)
  have hs := hw.smul t
  refine ⟨fun a ha => hs.low a (le_trans ha (neg_le_neg hR)), fun a ha => hs.high a (lt_of_le_of_lt hR ha)⟩

theorem rounding_distance_approximation_bound {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (hM : top_val (M.Sub Unit) = 1)
    {x v : M.F} {R : ℕ} (boolean_component_weight : v.bounded_support_step (R : ℝ)) {ε : ℝ} (hxv : dist x v ≤ ε) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R x) x ≤ 1 + 2 * ε := by
  have hc : step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) v = v := step_function_structure_entropy_decomposition_determinant.bounded_support_step.norm_bound_idempotent (R := (R : ℝ≥0)) (by simpa using boolean_component_weight)
  have hlip : dist (step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) x) v ≤ dist x v := by
    have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (L := M.Sub Unit) (R : ℝ≥0)).dist_le_mul x v
    rw [hc, NNReal.coe_one, one_mul] at this
    exact this
  have h_approx_bound_23 : dist (step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) x) (matrix_step_filtration_foundations.trunc_id_of_bounded R x) ≤ 1 := by
    have := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (L := M.Sub Unit) (θ := 0) one_pos (step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) x)
    rw [hM, Real.sqrt_one, mul_one] at this
    simpa [matrix_step_filtration_foundations.trunc_id_of_bounded] using this
  calc dist (matrix_step_filtration_foundations.trunc_id_of_bounded R x) x ≤ dist (matrix_step_filtration_foundations.trunc_id_of_bounded R x) (step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) x) + dist (step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) x) x :=
        dist_triangle _ _ _
    _ ≤ 1 + (dist (step_function_structure_entropy_decomposition_determinant.is_rat_trunc (R : ℝ≥0) x) v + dist v x) := by
        rw [dist_comm]; exact add_le_add h_approx_bound_23 (dist_triangle _ _ _)
    _ ≤ 1 + 2 * ε := by rw [dist_comm v x]; linarith

theorem cubic_inverse_inequality {T s : ℝ} (hT : 100 ≤ T) (hs : 0 ≤ s) : 2 * (s * (T ^ 3)⁻¹) ≤ s / T ^ 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm 2 s, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, ← mul_assoc]
  have h2 : 0 < (T ^ 2)⁻¹ := by positivity
  have h1 : 2 * T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one valuation_subring_integral]; linarith
  nlinarith

theorem diophantine_approximation_with_tight_error (hS : uniform_nonempty_property) (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z →
      ∃ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤
          1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c₀, hc₀⟩ := main_approximation_existence_multidimensional_sieve hS c₁
  refine ⟨c₀, fun c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J k ν hν hH σ' _ R hR₁ _ Z one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  have hz : ∀ u, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z))
      (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ 1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
    intro u
    obtain ⟨y, hy, hdy⟩ := (hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton J (ν u) (hH u)).2.2.2.1 Z one_point_weighted_sum_probabilistic_independence_bounds
    refine rounding_distance_approximation_bound w.A.mass (v := σ' • y) (scaling_approximation_bounds_3 hy.range σ' ?_) ?_
    · have : (0 : ℝ) ≤ 2 := by norm_num
      linarith
    · rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
      exact mul_le_mul_of_nonneg_left hdy σ'.coe_nonneg
  refine ⟨{ g := fun u => foldr_update (ν u)
            det := fun u => by simp [foldr_update, Matrix.det_fin_two]
            reduced_matrix_construction := fun u v huv => by
              have : (ν u : ℚ) ≠ ν v := by exact_mod_cast hν.ne huv
              simpa [foldr_update, eq_comm] using this
            z := fun u => matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z)
            R := fun _ => R
            int := fun u => matrix_step_filtration_foundations.trunc_satisfies_bound R _ }, fun _ => rfl, fun _ => rfl, hz⟩

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.diophantine_tight_error_bounds

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.global_zeta_properties

theorem diophantine_approximation_with_simplified_error (hS : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z →
      ∃ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ 2 + σ' / sc.T ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := diophantine_tight_error_bounds.diophantine_approximation_with_tight_error hS 3
  refine ⟨c₀, fun c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J k ν hν hH σ' h1 R hR₁ hR₂ Z one_point_weighted_sum_probabilistic_independence_bounds
    => ?_⟩
  obtain ⟨D, hg, h_nm, hd⟩ := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton J ν hν hH σ' h1 R hR₁ hR₂ Z one_point_weighted_sum_probabilistic_independence_bounds
  have v_le_bound_expr := diophantine_tight_error_bounds.cubic_inverse_inequality sc.sc_T_lower_bound σ'.coe_nonneg
  exact ⟨D, hg, h_nm, fun u => (hd u).trans (by linarith)⟩

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
