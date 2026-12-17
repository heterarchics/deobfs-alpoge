module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.approximation_transfer_2
public import Proofs.free_lattice_independence
public import Proofs.pairing_convexity_zmod
public import Proofs.lwe_rounding_error_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private def pointwise_apply_to_matrix (f : ℝ≥0 → ℝ≥0) (P : grid_function_type) : grid_function_type := fun j k => f (P j k)

private theorem pointwise_apply_commutes_with_eval {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : grid_function_type) (h η : ℝ) :
    (pointwise_apply_to_matrix f P).iterative_join h η = fun j μ => f (P.iterative_join h η j μ) := by
  funext j μ
  simp only [grid_function_type.iterative_join, pointwise_apply_to_matrix]; split_ifs <;> simp [hf]

private def scaled_matrix_construction {σ : Type} (κ : ℝ≥0) (P : σ → grid_function_type) (α : σ) : grid_function_type :=
  pointwise_apply_to_matrix (fun x => (1 / 2 : ℝ≥0) * (x + κ * x)) (P α)

private theorem scaled_measure_eq_smul {σ : Type} (κ : ℝ≥0) (P : σ → grid_function_type) (α : σ) (h η : ℝ) :
    (scale_predicate κ P α).iterative_join h η = κ • (P α).iterative_join h η := by
  have e := pointwise_apply_commutes_with_eval (f := fun x => κ * x) (by simp) (P α) h η
  funext j μ
  show (pointwise_apply_to_matrix (fun x => κ * x) (P α)).iterative_join h η j μ = κ * (P α).iterative_join h η j μ
  rw [e]

private theorem averaged_measure_eq_half_sum {σ : Type} (κ : ℝ≥0) (P : σ → grid_function_type) (α : σ) (h η : ℝ) :
    (scaled_matrix_construction κ P α).iterative_join h η = (1 / 2 : ℝ≥0) • ((P α).iterative_join h η + (scale_predicate κ P α).iterative_join h η) := by
  rw [scaled_measure_eq_smul]
  funext j μ
  simp only [scaled_matrix_construction, pointwise_apply_to_matrix, grid_function_type.iterative_join, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem averaged_partition_inherits_property {σ : Type} {κ : ℝ≥0} {P : σ → grid_function_type} {α : σ} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hκ : (scale_predicate κ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) : (scaled_matrix_construction κ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨ha, hl, hz, hs⟩ := hP
  obtain ⟨ha', hl', -, -⟩ := hκ
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => hs j k fun h0 => kernel_nonzero_2 ?_⟩
  · simp only [scaled_matrix_construction, pointwise_apply_to_matrix]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha k hab) (ha' k hab)) zero_le
  · simp only [scaled_matrix_construction, pointwise_apply_to_matrix]
    calc (1 / 2 : ℝ≥0) * (P α j k + κ * P α j k) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hl j k) (hl' j k)) zero_le
      _ = 1 := by norm_num
  · simp [scaled_matrix_construction, pointwise_apply_to_matrix, hz j k hj]
  · simp [scaled_matrix_construction, pointwise_apply_to_matrix, h0]

private theorem main_combination_bound_admissible_function_sieve {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q]
    {a b mm : ℕ → ℝ → ℝ≥0} {c : ℝ≥0} (hb : b = c • a) (hm : mm = (1 / 2 : ℝ≥0) • (a + b))
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : zmod_equidistribution_main.sieve_condition sc)
    (torsion_character_quotient_representation : w.field_sieve_data sc Q a) (six_condition_conjunction_structure : w.field_sieve_data sc Q b) (lie_exp_nilpotent_decomposition : w.field_sieve_data sc Q mm) {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q mm}
    (h_zeta_pow : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2) {w_theta_transform : structure_with_cell_distance_bound w sc q a} {h_cell_bound_b : structure_with_cell_distance_bound w sc q b} (ha : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main w_theta_transform)
    (hb' : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_bound_b) : corner_distance_structure (approximation_data_field_sieve_construction.smul c w_theta_transform.toapproximation_data_field_sieve_construction) h_cell_bound_b.toapproximation_data_field_sieve_construction ((1 + c) * zmod_equidistribution_main.sieve_decay_power sc 2) := by
  subst hm; subst hb
  exact spectral_character_approximation.zmod_equidistribution_main.convex_combination_bound_zmod_equidistribution_main c hQ pair_second_component hT torsion_character_quotient_representation six_condition_conjunction_structure lie_exp_nilpotent_decomposition h_zeta_pow ha hb'

private theorem scaled_bound_by_o1 {sc : sieve_parameter_context} {κ : ℝ≥0} (hT : 1 ≤ sc.T)
    (hκ : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (1 + (κ : ℝ)) * zmod_equidistribution_main.sieve_decay_power sc k ≤ o₁ sc := by
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc k := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have hp : (1 / 3 : ℝ) ^ 2 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
  have h5 : (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
  calc (1 + (κ : ℝ)) * zmod_equidistribution_main.sieve_decay_power sc k ≤ sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc k :=
        mul_le_mul_of_nonneg_right hκ he
    _ = sc.T ^ ((1 / 100 : ℝ) + -((1 / 3 : ℝ) ^ k)) := by unfold zmod_equidistribution_main.sieve_decay_power; rw [Real.rpow_add valuation_subring_integral]
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = o₁ sc := rfl

private def ceil_exp_admissible_function_sieve (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem ceil_exp_pos (x : ℝ) : 0 < ceil_exp_admissible_function_sieve x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem le_log_ceil_exp (x : ℝ) : x ≤ Real.log (ceil_exp_admissible_function_sieve x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast ceil_exp_pos x)]
  exact Nat.le_ceil _

private theorem log_ceil_exp_le_add_one {x : ℝ} (hx : 0 ≤ x) : Real.log (ceil_exp_admissible_function_sieve x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast ceil_exp_pos x), Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((ceil_exp_admissible_function_sieve x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

theorem move_commutes_with_scaling : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (κ : ℝ≥0),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (scale_predicate κ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (κ : ℝ) ≤ S₁ → 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → 1 ≤ Fintype.card σ →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (scale_predicate κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + radius_val) (κ * o + radius_val)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val κ hT _ hS hP coeff_complex_height_bound hz coordinate_satisfies_H hcz hr hR h_bound_89 hD tail_in_u
    hlo _ h_cubic h_kappa_exp_eq h_kappa_le_s h_tower_bound_2 _ s
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_abs_norm : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 :=
      le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_g3_fixed : (3 : ℝ) ≤ sc.T := h3.trans hT.1
    linarith [Real.exp_one_lt_d9]
  have integral_valued_implies_bounded_denominator : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_log_inverse_eq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [tail_in_u α]
  have h_log_ratio : lo + 30 * Real.log sc.T ≤ U := by push_cast at hlo; linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) coordinate_satisfies_H) hcz
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have omega1_relation : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (integral_valued_implies_bounded_denominator α)) (by linarith))
  obtain ⟨quadratic_form_eval_sieve_constructions, hQf⟩ : ∃ quadratic_form_eval_sieve_constructions : σ → ℕ, ∀ α, quadratic_form_eval_sieve_constructions α = ceil_exp_admissible_function_sieve (M α) := ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (quadratic_form_eval_sieve_constructions α) := fun α => ⟨by rw [hQf]; exact (ceil_exp_pos _).ne'⟩
  have t_plus_s1_ne : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ quadratic_form_eval_sieve_constructions α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [integral_valued_implies_bounded_denominator α]), t_plus_s1_ne]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ quadratic_form_eval_sieve_constructions α := by rw [hQf]; exact Nat.le_ceil _
  have hq_bound : ∀ α, lo ≤ Real.log (quadratic_form_eval_sieve_constructions α) := fun α => by
    rw [hQf]; exact le_trans (by rw [hM]; exact le_max_left _ _) (le_log_ceil_exp (M α))
  have h_log_bound_24 : ∀ α, Real.log (quadratic_form_eval_sieve_constructions α) ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hQf]
    refine le_trans (log_ceil_exp_le_add_one (omega1_relation α)) ?_
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [tail_in_u α]
    · rw [max_eq_left hle]; linarith
  have pair_second_component : ∀ α, Real.log (quadratic_form_eval_sieve_constructions α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_log_bound_24 α).trans h_cubic
  choose ζ' hζ' using fun α => (hS _ (h_kappa_exp_eq α)).2 (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  choose h_cell_distance_bound_2 h_zeta_pow using fun α => (hS _ (averaged_partition_inherits_property (hP α) (h_kappa_exp_eq α))).2 (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  have hcell : ∀ α, corner_distance_structure (approximation_data_field_sieve_construction.smul κ (s.ζ α).toapproximation_data_field_sieve_construction) (ζ' α).toapproximation_data_field_sieve_construction ((1 + κ) * zmod_equidistribution_main.sieve_decay_power sc 2) := fun α =>
    main_combination_bound_admissible_function_sieve (scaled_measure_eq_smul κ P α h η) (averaged_measure_eq_half_sum κ P α h η) (hQ α) (pair_second_component α) hT
      ((hS _ (hP α)).1 (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α)).some
      ((hS _ (h_kappa_exp_eq α)).1 (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α)).some
      ((hS _ (averaged_partition_inherits_property (hP α) (h_kappa_exp_eq α))).1 (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α)).some
      (h_zeta_pow α) (s.good α) (hζ' α)
  have hpi := matrix_word_data.corner_distance_structure.iInf_mem_x hcell
  have e2_intertwining : 0 ≤ (1 + (κ : ℝ)) * zmod_equidistribution_main.sieve_decay_power sc 2 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have hsq : Real.sqrt (∑ _α : σ, ((1 + (κ : ℝ)) * zmod_equidistribution_main.sieve_decay_power sc 2) ^ 2) =
      (1 + (κ : ℝ)) * zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq e2_intertwining, mul_comm]
  have h_special_eigenvector_2 := scaled_bound_by_o1 analytic_approx h_tower_bound_2 (k := 2) le_rfl
  have product_covering : ∀ X : product_finite_type → (∀ α, ZMod (q α)),
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).smul κ).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul κ (s.ζ α).toapproximation_data_field_sieve_construction).Y X :=
    fun X => entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes κ Finset.univ _
  refine ⟨⟨ζ', hζ', s.y.smul κ, ?_, ?_⟩, rfl, ?_⟩
  · exact matrix_word_data.predicate_smul_bound hr κ h_kappa_le_s (by linarith [hr.h_height_lower_bound_2])
      (le_trans hD (div_le_div_of_nonneg_left (by linarith [hr.s_lower_bound_2]) (by norm_num) (by norm_num)))
      s.rat
  · intro X hX
    have a1 := corner_distance_structure.smul κ s.Z_satisfies_relation X hX
    have a2 := hpi X hX
    rw [hsq, ← product_covering X] at a2
    have t := dist_triangle ((s.y.smul κ).Y X) (((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).smul κ).Y X)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X)
    have hs0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_right h_special_eigenvector_2 hs0
    nlinarith
  · intro δ hA
    have h1 := zmod_equidistribution_main.smul_preserves hT hcard h_cubic κ s.y
      (fun Q _ _ hl α => (hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2) hA
    have heq : approx_bound_fn h η (scale_predicate κ P) = fun α => κ • approx_bound_fn h η P α :=
      funext fun α => scaled_measure_eq_smul κ P α h η
    have h_sum_bound_3 := scaled_bound_by_o1 analytic_approx h_tower_bound_2 (k := 1) (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact matrix_word_data.le_monotone_in_delta (h1 Q hQ' (fun α => ⟨(hl α).1, (hl α).2.trans (by linarith)⟩) J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end spectral_character_approximation.canonical_submodule_pair
