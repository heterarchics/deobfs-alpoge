module
public import Proofs.witt_vector_modular_forms
public import Proofs.gauge_function_additivity
public import Proofs.zmod_shift_identity
public import Proofs.monotone_coefficient_matrix
import Proofs.zmod_coeff_map_surjective
import Proofs.bilinear_form_variance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.cone_pairing_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem omega_function_cong : uniform_random_variable fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
  have h := measurable_split_coordinates (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
      fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [lift_to_zmod_power]
    rw [scaled_grid_lattice.identity_coeff_at_index]
  rwa [e] at h

omit [NeZero p] in
private theorem cofinite_nonunit_implies_eventually {P : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → Prop}
    (h : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 → P ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} :
    Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

private theorem cone_smul_eq_matrix_action (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) =
      scalar_multiple_of_set_sequence (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [scalar_multiple_of_set_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem truncated_vector_property (k : Fin (r + 1) → ℕ) (n : ℕ) :
    antitone_finitely_supported n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem index_smul_cone_property (n : ℕ) (U : Set ℝ) :
    nonincreasing_in_index p (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

private theorem additive_in_argument {n : ℕ} {a b b' : mono_data r} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b)
    (hb' : all_satisfy_predicate n b') : cone_pairing_sum p n (b + b') a = cone_pairing_sum p n b a + cone_pairing_sum p n b' a := by
  unfold cone_pairing_sum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => additive_combinatorics_sieve.bilinear_form_additivity_additive_combinatorics_sieve (hb i) (hb' i) (ha i)

theorem main_bound_estimate_cone_pairing_bounds (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) :
    ∀ y, antitone_finitely_supported (m + 1) y → approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U) →
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) η := by
  classical
  intro y hy hgy
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω := omega_function_cong ι
  have h_chi_mul : MeasurableSet U := hU.measurableSet
  have hk : antitone_finitely_supported (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := truncated_vector_property (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have h_mem_subring : (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) = scalar_multiple_of_set_sequence (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U := cone_smul_eq_matrix_action (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hy2 : antitone_finitely_supported (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := by
    refine ⟨fun i => (hy.1 i).add (hk.1 i), fun i j hj => ?_⟩
    simp [hy.2 i j hj, not_lt.2 hj]
  have hsum : scalar_multiple_of_set_sequence (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U = (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) := by
    rw [h_mem_subring]
    funext i j μ
    simp only [scalar_multiple_of_set_sequence, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [add_mul]
  have h_t_eq_s : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence y U) := binomial_matrix_interpolation_properties.single_term_is_good hy h_chi_mul hUI
  have h_continuous_3 : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence c U) := binomial_matrix_interpolation_properties.single_term_is_good hc h_chi_mul hUI
  have hTi : all_satisfy_predicate (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) := by
    rw [h_mem_subring]
    exact binomial_matrix_interpolation_properties.single_term_is_good hk h_chi_mul hUI
  have hTs : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) := by
    rw [← hsum]
    exact binomial_matrix_interpolation_properties.single_term_is_good hy2 h_chi_mul hUI
  have h_nonincreasing : nonincreasing_in_index p (scalar_multiple_of_set_sequence (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U) := by
    intro i j μ hμ
    have hg := hgy i j μ hμ
    simp only [scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul] at hg ⊢
    split_ifs with hj
    · rw [← NNReal.coe_le_coe] at hg ⊢
      push_cast [Fin.coe_castSucc, Fin.val_succ] at hg ⊢
      nlinarith [hg]
    · simp [hy.2 _ j (not_lt.1 hj)]
  have h_bilinear_bound_3 : nonincreasing_in_index p (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) := by
    rw [← hsum]
    exact h_nonincreasing
  have cone_shift_eq : cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 =
      cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 ⊞₂ cone_with_integer_shift S (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 :=
    cone_eval_additive S h_t_eq_s hTi one_point_weighted_sum_probabilistic_independence_bounds (some 0)
  have h_total_degree_le_n := (cone_base_point_characterization S ι hφ (r := r) hU hUI ok hX).1
  have h_weyl_norm := shift_identity_evaluation.main_evaluation_theorem S ι hφ hU hUI ok hX hy
  have log_height_nonneg : (mapped_polynomial_element hφ (X := X) r).up ⊞₂ cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 =
      cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 := by
    have hcan := (mapped_polynomial_element hφ (X := X) r).top_relation.symm.between_add_n_identity h_weyl_norm.symm
    rw [cone_shift_eq, ← h_total_degree_le_n, op_commutativity]
    exact hcan
  have unit_ne_one_x : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 →
      inner_product_form (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) (η.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) =
        cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (scalar_multiple_of_set_sequence c U) := by
    intro s hs
    rw [hη.fib s hs, ← hsum]
    exact valuation_transformed_coefficients.valuation_of_transformed_coefficients S hU hUI ok hξ hc hy2 h_nonincreasing one_point_weighted_sum_probabilistic_independence_bounds
      (s.isUnit.map (WittVector.teichmuller p)) 0
  have hlim := martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0)) η
  simp only [martingale_type_via_monotone_linear_growth.principal_projection_identity] at hlim
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in Filter.cofinite,
      inner_product_form (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) (η.support_pair t) = cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (scalar_multiple_of_set_sequence c U) :=
    cofinite_nonunit_implies_eventually unit_ne_one_x
  have h_inner_le_norm : inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0)) η = cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (scalar_multiple_of_set_sequence c U) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun s h => h.symm))
  have hdn : inner_product_form (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero (witt_vector_mf_construction (U := U) (m := m) S ι c) = cone_pairing_sum p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (scalar_multiple_of_set_sequence c U) := by
    rw [h_total_degree_le_n, witt_vector_mf_construction, ← cone_eval_integer_shift_trivial S hTi (index_smul_cone_property (m + 1) U) one_point_weighted_sum_probabilistic_independence_bounds 1]
    exact cross_eval_same_residue S hTi h_continuous_3 one_point_weighted_sum_probabilistic_independence_bounds (some 1)
  have h_g_additive := additive_in_argument (p := p) h_continuous_3 h_t_eq_s hTi
  have height_product_bound_height_invariance_and_dependence := martingale_type_via_monotone_linear_growth.height_subadditivity_limit η ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (mapped_polynomial_element hφ (X := X) r).up
    (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U + (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0)
  rw [log_height_nonneg, hη.main_bound_estimate_cone_pairing_bounds, h_inner_le_norm, hdn, h_g_additive] at height_product_bound_height_invariance_and_dependence
  linarith

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.cone_pairing_bounds
