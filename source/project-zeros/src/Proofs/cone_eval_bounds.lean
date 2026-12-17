module
public import Proofs.sieve_approximation_estimate
public import Proofs.cone_distance_squared_bound
public import Proofs.cone_eval_mod_p

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

private theorem sum_eq_of_eq_on_support (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) (n : ℕ) {a a' : ℕ → ℝ → ℝ≥0}
    (h : ∀ j, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, a j μ = a' j μ) (E : product_finite_type → ZMod (p ^ n)) :
    additive_combinatorics_sieve.mollifier_function_construction S n a E = additive_combinatorics_sieve.mollifier_function_construction S n a' E := by
  unfold additive_combinatorics_sieve.mollifier_function_construction
  refine finset_sum_congr_modular_pair_constructions fun j _ => ?_
  congr 1
  funext μ
  by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, h j μ hμ, h (j + 1) μ hμ]
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

private theorem cone_multi_eval_ae_congruence (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) (n : ℕ) {σ : Type} [Fintype σ] {a a' : σ → ℕ → ℝ → ℝ≥0}
    (h : ∀ α j, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, a α j μ = a' α j μ) (E : product_finite_type → σ → ZMod (p ^ n)) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n a E = additive_combinatorics_sieve.Cone.cone_module_from_family S n a' E := by
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family
  exact finset_sum_congr_modular_pair_constructions fun α _ => sum_eq_of_eq_on_support S n (h α) _

private theorem cone_vec_eval_ae_congruence (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) (n : ℕ) {r : ℕ} {a a' : mono_data r}
    (h : ∀ i j, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, a i j μ = a' i j μ) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (v : option_int_type) :
    cone_family_by_option_int S n a Z v = cone_family_by_option_int S n a' Z v := by
  cases v with
  | none => exact cone_multi_eval_ae_congruence S n (fun i => h (Fin.rev i)) Z
  | some t => exact cone_multi_eval_ae_congruence S n h _

private theorem scaled_norm_identity (ϖ : ℝ≥0) (v : Fin 3) : ϖ * mk_renaming_perm (Q_to_B v) = 5 * ϖ * (complement_weight v).toNNReal := by
  apply NNReal.eq
  fin_cases v <;> simp [mk_renaming_perm, Q_to_B, complement_weight, A] <;> norm_num <;> ring

theorem cone_distance_upper_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {κ m : ℕ}
    (mul_le_mul_right_3 : m < (P : ℕ)) {ϖ : ℝ≥0} (hϖ : 1 ≤ ϖ) {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥)
    (h_j_lower_bound : 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ))) (E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n))
    (hE : uniform_random_variable fun o α => E α o) :
    dist ((w.core P).core_morphism_map (ϖ⁻¹ • fibonacci_map_zmod_p (P : ℕ) (three_point_set_sieve_constructions P) (fun x => (ϖ * mk_renaming_perm (Q_to_B (three_point_index P x))) •
        span_of_finset_pairwise Finset.univ fun k : Fin κ =>
          cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) •
            additive_combinatorics_sieve.Cone.truncate_at_j sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
            (fun o i => E (k, i) o) (Q_to_B (three_point_index P x))) (option_int_type.mk_word P (some 0))))
      ((w.core P).core_morphism_map (((5 * m : ℕ) : ℝ≥0) • span_of_finset_pairwise Finset.univ fun k : Fin κ =>
        additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) sc.n
          (fun _ : Fin (m + 1) => additive_combinatorics_sieve.Cone.truncate_at_j sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
          (fun o i => E (k, i) o))) ≤
      Real.sqrt (κ * ((m + 1) * m ^ 2 * sc.n * Real.log P)) / ϖ := by
  have complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.rational_linear_map_integrality.1 P
  have h_varpi_ne_zero : ϖ ≠ 0 := (lt_of_lt_of_le one_pos hϖ).ne'
  set γ : ℝ → ℝ≥0 := 𝒥.indicator fun _ => (1 : ℝ≥0) with h_gcd_def
  set J' : Set ℝ := 𝒥 ∩ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) with hJ'
  set γ' : ℝ → ℝ≥0 := J'.indicator fun _ => (1 : ℝ≥0) with h_gamma_def_2
  have hγ : ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ), γ μ = γ' μ := by
    intro μ hμ
    by_cases h : μ ∈ 𝒥
    · rw [h_gcd_def, h_gamma_def_2, Set.indicator_of_mem h, Set.indicator_of_mem (show μ ∈ J' from ⟨h, hμ⟩)]
    · rw [h_gcd_def, h_gamma_def_2, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show μ ∉ J' from fun h' => h h'.1)]
  have h_reindex : ∀ j, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ),
      additive_combinatorics_sieve.Cone.truncate_at_j sc.n γ j μ = additive_combinatorics_sieve.Cone.truncate_at_j sc.n γ' j μ := by
    intro j μ hμ
    unfold additive_combinatorics_sieve.Cone.truncate_at_j
    split_ifs
    · exact hγ μ hμ
    · rfl
  have h_extra_47 : MeasurableSet J' := jacket_instance.inter (complex_structure_sq ▸ measurableSet_Ioo)
  have hmeas : Measurable γ' := measurable_const.indicator h_extra_47
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∃ B : ℝ≥0, ∀ μ, γ' μ ≤ B := ⟨1, fun μ => by
    rw [h_gamma_def_2]; unfold Set.indicator; split_ifs <;> simp⟩
  have hst : additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (additive_combinatorics_sieve.Cone.truncate_at_j sc.n γ') := additive_combinatorics_sieve.Cone.cone_unit_satisfies hmeas homogeneous_poly_eval_bound_galois_valuation_analytic_structure le_rfl
  have hUT : all_satisfy_predicate sc.n (decreasing_scalar_cone_sequence m sc.n γ') := fun i => by
    unfold decreasing_scalar_cone_sequence
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := hst
    refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨((m - (i : ℕ) : ℕ) : ℝ≥0) * B, fun j μ => ?_⟩,
      fun j μ => ?_, fun j hj => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
    · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]
  set Z : product_finite_type → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n) := fun ω k i => E (k, i) ω with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hE (Equiv.curry _ _ _)
  have h_set_eq_2 : ∀ k, uniform_random_variable fun ω => Z ω k := uniform_random_variable.stab_one (E := fun k ω => Z ω k) one_point_weighted_sum_probabilistic_independence_bounds
  have h_smooth_perturbation : J' ⊆ Set.Ici (2 * (((5 : ℝ≥0) * ϖ : ℝ≥0) : ℝ)) ∩ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) := by
    intro μ hμ
    refine ⟨?_, hμ.2⟩
    have := h_j_lower_bound hμ.1
    simp only [Set.mem_Ici] at this ⊢
    push_cast
    linarith
  have key := multi_cone_distance_squared_bound (w.sys P h7) w.rational_linear_map_integrality sc.n_at_least_one h7 mul_le_mul_right_3 one_point_weighted_sum_probabilistic_independence_bounds h_extra_47 h_smooth_perturbation
  have hL : (fun x => (ϖ * mk_renaming_perm (Q_to_B (three_point_index P x))) • span_of_finset_pairwise Finset.univ fun k : Fin κ =>
      cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • additive_combinatorics_sieve.Cone.truncate_at_j sc.n γ)
        (fun o i => E (k, i) o) (Q_to_B (three_point_index P x))) =
      fun x => span_of_finset_pairwise Finset.univ fun k : Fin κ =>
        cone_family_by_option_int (w.sys P h7) sc.n (((5 : ℝ≥0) * ϖ * (complement_weight (three_point_index P x)).toNNReal) • decreasing_scalar_cone_sequence m sc.n γ')
          (fun ω => Z ω k) (Q_to_B (three_point_index P x)) := by
    funext x
    rw [scaled_norm_identity, scalar_mul_sum_commutes]
    refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
    rw [linear_in_first_arg (w.sys P h7) hUT _ (h_set_eq_2 k)]
    congr 1
    refine cone_vec_eval_ae_congruence (w.sys P h7) sc.n (fun i j μ hμ => ?_) _ _
    simp only [decreasing_scalar_cone_sequence, Pi.smul_apply]
    rw [h_reindex j μ hμ]
  have h_derivative_bound : (span_of_finset_pairwise Finset.univ fun k : Fin κ => additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => additive_combinatorics_sieve.Cone.truncate_at_j sc.n γ) (fun o i => E (k, i) o)) =
      span_of_finset_pairwise Finset.univ fun k : Fin κ => additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => additive_combinatorics_sieve.Cone.truncate_at_j sc.n γ') fun ω => Z ω k :=
    finset_sum_congr_modular_pair_constructions fun k _ => cone_multi_eval_ae_congruence (w.sys P h7) sc.n (fun _ j μ hμ => h_reindex j μ hμ) _
  have quadratic_fourier_bound : (span_of_finset_pairwise Finset.univ fun k : Fin κ => additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • additive_combinatorics_sieve.Cone.truncate_at_j sc.n γ') fun ω => Z ω k) =
      ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • span_of_finset_pairwise Finset.univ fun k : Fin κ => additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => additive_combinatorics_sieve.Cone.truncate_at_j sc.n γ') fun ω => Z ω k := by
    rw [scalar_mul_sum_commutes]
    exact finset_sum_congr_modular_pair_constructions fun k _ => additive_combinatorics_sieve.Cone.smul_rational_approximation_construction (w.sys P h7) (fun _ => hst) _ (h_set_eq_2 k)
  have hc : ((5 * m : ℕ) : ℝ≥0) = ϖ⁻¹ * ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) := by
    field_simp
    push_cast
    ring
  rw [hL, h_derivative_bound, hc, ← smul_smul, ← quadratic_fourier_bound, (w.core P).core_map_is_isometry.dist_eq, normed_smul_metric_space.dist_smul_nnreal,
    div_eq_inv_mul, NNReal.coe_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end spectral_character_approximation.Filter.approximation_bounds
