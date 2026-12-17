module

public import Proofs.zmod_gauss_lift
public import Proofs.low_degree_approx_error
public import Proofs.operator_norm_and_concentration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem symmetric_diophantine_approximation_main_10 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) : inner_product_form x y = inner_product_form y x := by
  simp only [inner_product_form, dist_comm]
  ring

private theorem card_log_bound_diophantine_approximation_main_10 (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [main_structure_spectral_character_approximation.top]
  rw [htop, Real.log_pow]
  have log_witness_bound : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_z_nonneg).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_param_12 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ jac_det_field (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (log_witness_bound.trans h_log_bound_166) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h_param_12) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg h_z_nonneg.le (by linarith [E.lower_bound_z] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

theorem main_approximation_theorem_diophantine_approximation_main_10 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (Ê : ν → product_finite_type → vec_mod_q E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ]
      (V : product_finite_type → Γ) (z : E.w.W.M.F), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (m : ℝ) ≤ E.Z →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.good_norm_condition m r (q i)) → E.family_independence X → uniform_random_variable (fun ω => ((fun i => Ê i ω), V ω)) →
      (∀ i, probability_x (fun ω => Ê i ω ≠ E.lift_to_power r (X i) ω) ≤ E.sc.τ / 8) → E.stewart_theorem_identity z → norm_from_origin z ≤ E.Z ^ κ → stabilizer_of_coloring V z →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_intro_14⟩ := stability_under_perturbation (L := L) κ (k + κ + 1)
  obtain ⟨c₂, hST⟩ := multilinear_decomposition_approximation.low_degree_approximation_error_bound (L := L) κ (k + 1)
  refine ⟨k', max (max c₁ c₂) 7, ?_⟩
  intro E hE ν _ _ m r a q _ X Ê Γ _ V z hν _hm hr unit_factorization_2 val_approximation h_domain hX encoding_bound_2 h_log_height_bound_7 hz h_z_eq_neg_sum hzV
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_conditional_midpoint : E.valid_encoding_structure_conditional_midpoint_protocol 7 := hE.mono (le_max_right _ _)
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have h_log_height_le : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ jac_det_field (by norm_num))
    exact_mod_cast h5.trans (Nat.le_ceil _)
  obtain ⟨is_bounded_element_bounded_integer_matrix_constructions, h_lift_surjective, hres⟩ := zmod_pair_lifting.lift_family_surjective E r h_log_height_le Ê V encoding_bound_2
  have h_q_le_top : ∀ i, q i ≤ E.top := fun i => by
    rcases (h_domain i).2.2 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
    · exact h.le
  have h_aux_height_4 : ∀ i, E.good_norm_condition m r E.top := fun i =>
    ⟨(h_domain i).1.trans (by exact_mod_cast h_q_le_top i), (h_domain i).2.1.trans (h_q_le_top i), Or.inr rfl⟩
  have param_size_constraints : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) E.top := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := unit_factorization_2 i
    exact ⟨h1, h2, h3, h4, h5.trans (by exact_mod_cast h_q_le_top i), card_log_bound_diophantine_approximation_main_10 E h_conditional_midpoint⟩
  haveI : ∀ i : ν, NeZero ((fun _ : ν => E.top) i) := fun _ => E.top_ne_zero_x
  have hXs : E.family_independence (q := fun _ : ν => E.top) is_bounded_element_bounded_integer_matrix_constructions := independent_family_measure.indep_fst (E := fun ω i => is_bounded_element_bounded_integer_matrix_constructions i ω) (E' := V) h_lift_surjective
  have h_preimage_mem : ∀ i, probability_x (fun o => E.lift_to_power r (X i) o ≠ E.lift_to_power r (is_bounded_element_bounded_integer_matrix_constructions i) o) ≤ E.sc.τ / 8 := fun i => by
    rw [hres i]
    have he : (fun o => E.lift_to_power r (X i) o ≠ Ê i o) = (fun o => Ê i o ≠ E.lift_to_power r (X i) o) :=
      funext fun o => propext ne_comm
    rw [he]
    exact h_log_height_bound_7 i
  have hdist := h_intro_14 E h_approx_condition m r a q (fun _ => E.top) X is_bounded_element_bounded_integer_matrix_constructions hν unit_factorization_2 param_size_constraints val_approximation h_domain h_aux_height_4 hX hXs h_preimage_mem
  have h_norm_bound_13 := hST E h_prob_indep_bound_5 m a (fun _ => E.top) is_bounded_element_bounded_integer_matrix_constructions V z hν param_size_constraints h_lift_surjective hz hzV
  have hlip := cross_inner_product_approx (E.S.residual_map z) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => E.top) is_bounded_element_bounded_integer_matrix_constructions))
  have h_red : norm_from_origin (E.S.residual_map z) = norm_from_origin z := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S) z
  have hκ : E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_z_nonneg.ne'), one_mul]
  have h_sum_bound_3 : norm_from_origin (E.S.residual_map z) * dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a (fun _ => E.top) is_bounded_element_bounded_integer_matrix_constructions)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [h_red, ← hκ]
    exact mul_le_mul h_z_eq_neg_sum hdist dist_nonneg (by positivity)
  have hfin : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h1 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_z_nonneg]
      linarith [E.lower_bound_z]
    nlinarith
  rw [symmetric_diophantine_approximation_main_10] at h_norm_bound_13 ⊢
  have h3 := (abs_le.mp hlip).2
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
