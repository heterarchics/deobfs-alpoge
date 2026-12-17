module
public import Proofs.sub_infimum_valuation
public import Proofs.height_map_lower_bound
public import Proofs.coloring_type_closure
public import Proofs.injective_matrix_measure
public import Proofs.eigenvector_step_bound
public import Proofs.step_function_coloring_bounds
public import Proofs.house_coefficient_bounds_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem exists_constant_bound_for_weighted_sum_inequality : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.matrix_family_structure k), E.bounded_prime_predicate (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.antitone_word_structure E s W → ∀ n : ℤ,
      h.normalized_degree (sub_infimum E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ Finset.range (s v), h.normalized_degree ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (finite_strict_complete_distance.theta_log_map (W (n - 3)) - finite_strict_complete_distance.theta_log_map (W (n + 2))) -
          c * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
        h.normalized_degree (sub_infimum E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨C, spectrum_map_comp_3, h_normal_form⟩ := submodule_step_coloring_bounds.main_step_existence (h := h)
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log C / Real.log 2 with ha
  set lifted_derivation : ℝ := Real.log (Fintype.card h.D) with h_finrank_pos
  have ha0 : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg C) h_log_two_nonneg.le
  have hD0 : 0 ≤ lifted_derivation := Real.log_natCast_nonneg _
  refine ⟨4 * (a + 3) + 36 + 36 * lifted_derivation, by linarith, ?_⟩
  intro k hk E h₀ s W hW n
  obtain ⟨isomorphism_data_affine_map_intertwining, hinj, hN, measurable_g⟩ := h_normal_form hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  have h_iterate_bound_23 : 1 ≤ ∑ v, s v :=
    (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))
  have one_le_h : 1 ≤ E.H := E.one_le
  set Z := matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
    with one_point_weighted_sum_probabilistic_independence_bounds
  have h_morphism_eval_2 : h.W.sub_module_closure_inductive Z := submodule_step_coloring_bounds.of_pi_x fun p => (E.fin p.1).2 _
  have h_val_of_construction := valuation_of_construction E s n (2 * ∑ v, s v + 1)
  have w_omega_bound : h.W.sub_module_closure_inductive ((sub_infimum E s n (2 * ∑ v, s v + 1)).sum_submodule Z) := submodule_step_coloring_bounds.of_submodule_step_coloring_bounds h_val_of_construction h_morphism_eval_2
  have h_submodule_closure : h.W.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) :=
    submodule_step_coloring_bounds.of_pow_2 (hW.word _)
  have hle := submodule_step_coloring_bounds.combined_step_bound E hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
  have hN1 : 1 ≤ C * (2 * E.H) ^ (3 * ∑ v, s v) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hrel := h.toExt.height_map_lower_bound w_omega_bound h_submodule_closure hle isomorphism_data_affine_map_intertwining hinj hN1 hN
  rw [measurable_g, submodule_step_coloring_bounds.injective_matrix_preserves_sub_pow_measure (by rw [hcard, Fintype.card_fin]) isomorphism_data_affine_map_intertwining hinj (hW.word _), hcard,
    Fintype.card_fin] at hrel
  have deg_submodule_elimination : h.normalized_degree ((sub_infimum E s n (2 * ∑ v, s v + 1)).sum_submodule Z) =
      h.normalized_degree (sub_infimum E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), h.normalized_degree ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [h.toExt.submodule_rank_additivity _ _ h_val_of_construction h_morphism_eval_2, one_point_weighted_sum_probabilistic_independence_bounds, h.toExt.height_sup_additivity_supremum_rank_additivity (fun p : (Σ v, Fin (s v)) =>
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) fun p => (E.fin p.1).2 _, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun i => h.normalized_degree ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)
  have hT : h.normalized_degree (sub_infimum E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) =
      h.normalized_degree (sub_infimum E s (n + 1) (3 * ∑ v, s v + 1)) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by omega]
  rw [deg_submodule_elimination, hT] at hrel
  have h_log_bound_nonneg := submodule_step_coloring_bounds.step_function_bound_submodule_step_coloring_bounds hk E hW n
  have log_cubed_bound_5 : finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * finite_strict_complete_distance.theta_log_map (W (n + 2)) := by
    rw [finite_strict_complete_distance.sub_measure_pow_scaling, hcard]
  have hΔ : 0 ≤ finite_strict_complete_distance.theta_log_map (W (n - 3)) - finite_strict_complete_distance.theta_log_map (W (n + 2)) :=
    sub_nonneg.2 (finite_strict_complete_distance.rank_monotone_in_naturals (hW.anti (by omega)))
  have hc3 : ((3 * ∑ v, s v + 1 : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  have norm_inv_two_complex_le_one : ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc3] at h_log_bound_nonneg
  rw [norm_inv_two_complex_le_one] at log_cubed_bound_5 hrel
  have h_h_bound : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast one_le_h
  have hσ : (1 : ℝ) ≤ ((∑ v, s v : ℕ) : ℝ) := by exact_mod_cast h_iterate_bound_23
  have h_zero_ne_denom : ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (C : ℝ) * (2 * (E.H : ℝ)) ^ (3 * ∑ v, s v) := by
    push_cast; ring
  have log_bound_8 : Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) =
      Real.log C + 3 * ((∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by
    rw [h_zero_ne_denom, Real.log_mul (by exact_mod_cast (show C ≠ 0 by omega)) (pow_ne_zero _ (by linarith)),
      Real.log_pow]
    push_cast
    ring
  have h_lambda_nonneg : 0 ≤ Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hM1 : 3 * entropy_bound_m (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    have h1 : entropy_bound_m (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ entropy_bound_m (12 * ∑ v, s v) :=
      entropy_bound_m_is_monotone (by omega)
    have h2 : entropy_bound_m (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold entropy_bound_m
      push_cast
      ring_nf
    linarith
  have h_log_def : 1 ≤ Real.log (24 * ((∑ v, s v : ℕ) : ℝ)) := by
    have he : Real.exp 1 ≤ 24 * ((∑ v, s v : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he
  set σ : ℝ := ((∑ v, s v : ℕ) : ℝ) with sigma_def
  set ℓ : ℝ := Real.log (2 * (E.H : ℝ)) with h_lift_sum
  set Δ : ℝ := finite_strict_complete_distance.theta_log_map (W (n - 3)) - finite_strict_complete_distance.theta_log_map (W (n + 2)) with delta_def
  set log_val : ℝ := Real.log (24 * σ) with h_def_log
  set lam_eq : ℝ := Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) with sc_lambda_def
  have height_bound_9 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have nonneg_l : 0 ≤ ℓ := h_log_two_nonneg.le.trans height_bound_9
  have h_factorial_bound : lam_eq ≤ (a + 3) * σ * ℓ := by
    rw [log_bound_8]
    have h0 : Real.log C = a * Real.log 2 := by rw [ha, div_mul_cancel₀ _ h_log_two_nonneg.ne']
    have h1 : a * Real.log 2 ≤ a * ℓ := mul_le_mul_of_nonneg_left height_bound_9 ha0
    have h2 : a * ℓ * 1 ≤ a * ℓ * σ := mul_le_mul_of_nonneg_left hσ (mul_nonneg ha0 nonneg_l)
    nlinarith
  have H_product_rule : (finite_strict_complete_distance.theta_log_map ((sub_infimum E s n (2 * ∑ v, s v + 1)).sum_submodule Z) -
      finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) * lam_eq ≤
      (4 * (a + 3) + 36 + 36 * lifted_derivation) * σ ^ 2 * ℓ * Δ := by
    have hX : finite_strict_complete_distance.theta_log_map ((sub_infimum E s n (2 * ∑ v, s v + 1)).sum_submodule Z) -
        finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) ≤ (3 * σ + 1) * Δ := by
      rw [log_cubed_bound_5, delta_def]
      nlinarith
    have hP : 0 ≤ Δ * (a + 3) * σ * ℓ :=
      mul_nonneg (mul_nonneg (mul_nonneg hΔ (by linarith)) (by linarith)) nonneg_l
    have hQ : 0 ≤ σ ^ 2 * ℓ * Δ := mul_nonneg (mul_nonneg (by positivity) nonneg_l) hΔ
    have h1 := mul_le_mul_of_nonneg_right hX h_lambda_nonneg
    have h2 : (3 * σ + 1) * Δ * lam_eq ≤ (3 * σ + 1) * Δ * ((a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_left h_factorial_bound (mul_nonneg (by linarith) hΔ)
    have h3 : (3 * σ + 1) * (Δ * (a + 3) * σ * ℓ) ≤ (4 * σ) * (Δ * (a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have h4 : 0 ≤ (36 + 36 * lifted_derivation) * (σ ^ 2 * ℓ * Δ) := mul_nonneg (by linarith) hQ
    linarith [h1, h2, h3, h4]
  have hM2 : 3 * ((3 * σ + 1) + 2 * (3 * σ + 1)) * lifted_derivation ≤ 36 * lifted_derivation * σ * log_val := by
    have h1 : 0 ≤ lifted_derivation * (σ - 1) := mul_nonneg hD0 (by linarith)
    have h2 : 0 ≤ lifted_derivation * σ * (log_val - 1) := mul_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)
    linarith only [h1, h2]
  have hA : 0 ≤ 4 * (a + 3) * σ * log_val := by
    have : 0 ≤ log_val := by linarith
    positivity
  linarith only [hrel, H_product_rule, hM1, hM2, hA]

end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field
